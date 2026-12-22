import PhysNet
import PhysCoverGrid
/-! A one-step stopping certificate for the bent grid. The squared speed
controls both the first-order quota and the cubic correction. -/
open Real Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000

variable {m K : ℕ} {Z c D ε J x t w : ℝ} {h : ℝ → ℝ}


structure GridParams (c D ε : ℝ) : Prop where
  hc : 0 < c
  hd : 0 < D
  ha : 0 < qa c
  hac : qa c < c/2
  hk : 0 < cubic c D
  he : 0 < ε

def ceilPay (c D ε : ℝ) := 13*cubic c D/qa c + ε

def stepPay (c D : ℝ) :=
  1 + 20*c/sqrt (qa c) + 130*cubic c D*c/(qa c)^2

def quotaValue (m : ℕ) (c D ε x v : ℝ) :=
  2*x*v-payBack c D ε v*(x^2/m)

def room (m : ℕ) (c D ε x : ℝ) : Prop :=
  0 < m ∧ 1 ≤ x ∧ x ≤ m ∧ 2*x*sqrt (3*c) ≤ m/2 ∧
    ceilPay c D ε*(x/m) ≤ sqrt (qa c)

namespace GridParams
variable (p : GridParams c D ε)

include p

lemma ac : qa c < c := by linarith only [p.hc,p.hac]

lemma ca : 0 < c-qa c := sub_pos.mpr p.ac

lemma ceilPay_pos : 0 < ceilPay c D ε := by
  have := p.hk
  have := p.ha
  have := p.he
  unfold ceilPay
  positivity

lemma stepPay_pos : 0 < stepPay c D := by
  have := p.hk
  have := p.ha
  have := p.hc
  unfold stepPay
  positivity

lemma pay_nonneg (v : ℝ) : 0 ≤ payBack c D ε v :=
  add_nonneg (div_nonneg (mul_nonneg (by norm_num) p.hk.le) (sq_nonneg _)) p.he.le

lemma pay_upper {v : ℝ} (hv : sqrt (qa c) ≤ v) :
    payBack c D ε v ≤ ceilPay c D ε := by
  have h : qa c ≤ v^2 := (sq_sqrt p.ha.le).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) hv 2)
  exact add_le_add (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) p.hk.le) p.ha h)
    le_rfl

lemma atom_lower (m K : ℕ) (u : Fin m → ℕ) : (m:ℝ)*qa c ≤ atom m K c u := by
  have g : 0 ≤ Wide.Q u := sum_nonneg fun _ _ => sq_nonneg _
  have := p.ca
  have := p.ha
  unfold atom
  exact le_add_of_nonneg_left (by positivity)

lemma speed_lower (hm : 0 < m) (K : ℕ) (u : Fin m → ℕ) :
    sqrt (qa c) ≤ speed m K c u := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  apply le_min (sqrt_le_sqrt (by linarith only [p.hac,p.hc]))
  apply sqrt_le_sqrt
  rw [le_div_iff₀ hm',mul_comm]
  exact p.atom_lower _ _ _

lemma speed_square (hm : 0 < m) (K : ℕ) (u : Fin m → ℕ) :
    (speed m K c u)^2 * m ≤ atom m K c u := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have A := (mul_nonneg hm'.le p.ha.le).trans (p.atom_lower m K u)
  have h := pow_le_pow_left₀ ((sqrt_nonneg _).trans (p.speed_lower hm K u))
    (show speed m K c u ≤ sqrt (atom m K c u/m) from min_le_right _ _) 2
  rw [sq_sqrt (div_nonneg A hm'.le)] at h
  exact (le_div_iff₀ hm').mp h

omit p in
private lemma q_step {u l : Fin m → ℕ}
    (hu : ∑ i, u i = K) (hl : ∑ i, l i = K+1) (hul : ∀ i, u i ≤ l i) :
    Wide.Q l - Wide.Q u ≤ 2 * sqrt (Wide.Q u) + 1 := by
  have diff : ∑ i, ((l i : ℝ)-u i) = 1 := by
    rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,hl,hu]
    push_cast
    ring
  have mono (i : Fin m) : 0 ≤ (l i : ℝ)-u i :=
    sub_nonneg.mpr (by exact_mod_cast hul i)
  unfold Wide.Q
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, (2 * sqrt (Wide.Q u) + 1) * ((l i : ℝ)-u i) := by
      apply sum_le_sum
      intro i _
      have add : (l i : ℝ)-u i ≤ 1 :=
        (single_le_sum (fun j _ => mono j) (mem_univ i)).trans_eq diff
      have sq : (u i : ℝ)^2 ≤ Wide.Q u :=
        single_le_sum (f := fun j => (u j : ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
      have hi : (u i:ℝ) ≤ sqrt (Wide.Q u) := by simpa using sqrt_le_sqrt sq
      linarith only [mul_le_mul_of_nonneg_right
        (show (l i:ℝ)+u i ≤ 2*sqrt (Wide.Q u)+1 by linarith only [hi,add]) (mono i)]
    _ = _ := by rw [← mul_sum,diff,mul_one]; rfl

lemma step_square {u l : Fin m → ℕ} (hm : 0 < m)
    (hu : ∑ i, u i = K) (hl : ∑ i, l i = K+1) (hul : ∀ i, u i ≤ l i) :
    (speed m (K+1) c l)^2 - (speed m K c u)^2 ≤ 10*c/sqrt m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : (1:ℝ) ≤ sqrt m := one_le_sqrt.mpr (by exact_mod_cast hm)
  have hc := p.hc
  have ha := p.ha
  have s₀ : 0 ≤ speed m (K+1) c l := le_min (sqrt_nonneg _) (sqrt_nonneg _)
  have pos : 0 ≤ 10*c/sqrt m := by positivity
  rcases le_total (sqrt (3*c)) (sqrt (atom m K c u/m)) with g|g
  · rw [show speed m K c u = sqrt (3*c) from min_eq_left g]
    exact le_trans (sub_nonpos.mpr (pow_le_pow_left₀ s₀ (min_le_left _ _) 2)) pos
  have A := (mul_nonneg hm'.le ha.le).trans (p.atom_lower m K u)
  have eq : (speed m K c u)^2*m = atom m K c u := by
    rw [speed,min_eq_right g,sq_sqrt (div_nonneg A hm'.le),div_mul_cancel₀ _ hm'.ne']
  have h0 := pow_le_pow_left₀ (sqrt_nonneg _) g 2
  rw [sq_sqrt (div_nonneg A hm'.le),sq_sqrt (by positivity)] at h0
  have lim := (div_le_iff₀ hm').mp h0
  have q0 : 0 ≤ Wide.Q u := sum_nonneg fun _ _ => sq_nonneg _
  have q : Wide.Q u ≤ 6*m := by
    apply le_of_mul_le_mul_left _ hc
    unfold atom at lim
    linarith only [lim,mul_le_mul_of_nonneg_right p.hac.le q0,
      show 0 ≤ qa c*K by positivity,show 0 ≤ (m:ℝ)*qa c by positivity]
  have bnd : sqrt (Wide.Q u) ≤ 3*sqrt m := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [q,hm',sq_sqrt hm'.le]⟩
  have d : Wide.Q l - Wide.Q u ≤ 7*sqrt m := by
    linarith only [q_step hu hl hul,bnd,h1]
  have add : atom m (K+1) c l - atom m K c u ≤ 10*c*sqrt m := by
    unfold atom
    push_cast
    linarith only [mul_le_mul_of_nonneg_left d p.ca.le, mul_le_mul_of_nonneg_left h1 ha.le,
      mul_nonneg ha.le (sqrt_nonneg m),mul_nonneg hc.le (sqrt_nonneg m)]
  apply le_of_mul_le_mul_right _ hm'
  have e : (10*c/sqrt m)*m = 10*c*sqrt m := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    linarith only [congrArg (fun z : ℝ => c*z) (sq_sqrt hm'.le)]
  rw [e]
  linarith only [add,eq,p.speed_square hm (K+1) l]

private lemma step_bound {v z : ℝ} (hm : 0 < m) (hx : 1 ≤ x) (hxm : x ≤ m)
    (hv : sqrt (qa c) ≤ v) (hz : sqrt (qa c) ≤ z)
    (gap : z^2-v^2 ≤ 10*c/sqrt m) :
    quotaValue m c D ε x z - quotaValue m c D ε x v + 1 ≤ stepPay c D*(1+x/sqrt m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hx' := zero_lt_one.trans_le hx
  have ha := p.ha
  have hc := p.hc
  have hk := p.hk
  have vp := (sqrt_pos_of_pos ha).trans_le hv
  have zp := (sqrt_pos_of_pos ha).trans_le hz
  have linear : z-v ≤ 10*c/sqrt (qa c)/sqrt m := by
    rcases le_total z v with g|g
    · exact (sub_nonpos.mpr g).trans (by positivity)
    rw [div_right_comm,le_div_iff₀ (sqrt_pos_of_pos ha)]
    linarith only [gap,mul_le_mul_of_nonneg_left (hv.trans
      (le_add_of_nonneg_left zp.le)) (sub_nonneg.mpr g)]
  have denom : (qa c)^2 ≤ v^2*z^2 := by
    have g := pow_le_pow_left₀ (sqrt_nonneg _) hv 2
    have j := pow_le_pow_left₀ (sqrt_nonneg _) hz 2
    rw [sq_sqrt ha.le] at g j
    rw [sq]
    exact mul_le_mul g j ha.le (sq_nonneg _)
  have pay : payBack c D ε v - payBack c D ε z ≤
      130*cubic c D*c/(qa c)^2/sqrt m := by
    calc
      _ = 13*cubic c D*(z^2-v^2)/(v^2*z^2) := by
        unfold payBack
        field_simp
        ring
      _ ≤ (13*cubic c D*(10*c/sqrt m))/(qa c)^2 := by
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left gap
          (by positivity : 0 ≤ 13*cubic c D)) (by positivity : 0 ≤ v^2*z^2)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) denom)
      _ = _ := by ring
  have yx : x^2/m ≤ x := by
    rw [div_le_iff₀ hm',sq]
    exact mul_le_mul_of_nonneg_left hxm hx'.le
  have paid := (mul_le_mul_of_nonneg_right pay (by positivity : 0 ≤ x^2/m)).trans
    (mul_le_mul_of_nonneg_left yx (by positivity))
  unfold quotaValue stepPay
  have a₁ : 0 ≤ 20*c/sqrt (qa c) := by positivity
  have a₂ : 0 ≤ 130*cubic c D*c/(qa c)^2 := by positivity
  have a₃ : 0 ≤ x/sqrt m := by positivity
  simp only [div_eq_mul_inv] at paid linear a₁ a₂ a₃ ⊢
  linarith only [paid,a₁,a₂,a₃,mul_le_mul_of_nonneg_left linear hx'.le]

lemma predecessor {u l : Fin m → ℕ} (hm : room m c D ε x)
    (hJ : stepPay c D ≤ J)
    (hu : ∑ i, u i = K) (hl : ∑ i, l i = K+1) (hul : ∀ i, u i ≤ l i)
    (fail : quotaValue m c D ε x (speed m K c u) < radius m K) :
    quotaValue m c D ε x (speed m (K+1) c l) - J*(1+x/sqrt m) ≤ radius m (K+1) := by
  have hx := zero_lt_one.trans_le hm.2.1
  have g := (p.step_bound hm.1 hm.2.1 hm.2.2.1 (p.speed_lower hm.1 K u)
    (p.speed_lower hm.1 (K+1) l) (p.step_square hm.1 hu hl hul)).trans
    (mul_le_mul_of_nonneg_right hJ (by positivity))
  unfold radius at fail ⊢
  push_cast
  linarith only [g,fail]

lemma q_upper (hx : 1 ≤ x) (u : Fin m → ℕ) (K : ℕ) :
    quotaValue m c D ε x (speed m K c u) ≤ 2*x*sqrt (3*c) := by
  have hx' := zero_lt_one.trans_le hx
  exact (sub_le_self _ (mul_nonneg (p.pay_nonneg _) (by positivity))).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))

lemma q_lower (hm : room m c D ε x) (u : Fin m → ℕ) (K : ℕ) :
    0 ≤ quotaValue m c D ε x (speed m K c u) := by
  have hx := zero_lt_one.trans_le hm.2.1
  have hl := p.speed_lower hm.1 K u
  have g := (mul_le_mul_of_nonneg_right (p.pay_upper hl) (by positivity : 0 ≤ x/m)).trans
    hm.2.2.2.2
  unfold quotaValue
  simp only [div_eq_mul_inv] at g ⊢
  linarith only [mul_le_mul_of_nonneg_left (g.trans hl) hx.le,
    mul_nonneg hx.le ((sqrt_nonneg _).trans hl)]

end GridParams

/-- The public counting filter remembers only a necessary condition. For
the chosen box we also retain the passing test, which pays for its cost. -/
abbrev GridTicket (m : ℕ) (c D ε J x : ℝ) :=
  Σ j : Fin (m+2), ↥(keep m j.val c D ε J x)

def slots (a : GridTicket m c D ε J x) (i : Fin m) : ℕ := (a.2.val i).val
def pace (a : GridTicket m c D ε J x) := speed m a.1.val c (slots a)
def paid (a : GridTicket m c D ε J x) : Prop :=
  radius m a.1.val ≤ quotaValue m c D ε x (pace a)

lemma slots_total (a : GridTicket m c D ε J x) : ∑ i, slots a i = a.1.val :=
  (mem_filter.mp (mem_filter.mp a.2.property).1).2

lemma slots_sum (a : GridTicket m c D ε J x) : ∑ i, (slots a i : ℝ) = a.1.val :=
  by exact_mod_cast slots_total a

lemma slots_upper (a : GridTicket m c D ε J x) : a.1.val ≤ m+1 :=
  Nat.le_of_lt_succ a.1.isLt

lemma card_tickets (m : ℕ) (c D ε J x : ℝ) :
    (Fintype.card (GridTicket m c D ε J x) : ℝ) =
      ∑ K ∈ range (m+2), ((keep m K c D ε J x).card : ℝ) := by
  simp only [GridTicket,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum]
  exact Fin.sum_univ_eq_sum_range (fun K => ((keep m K c D ε J x).card : ℝ)) _

namespace GridParams
variable (p : GridParams c D ε)
include p

lemma slots_lower (hm : room m c D ε x) {a : GridTicket m c D ε J x} (pass : paid a) :
    (m:ℝ)/2 ≤ (a.1.val:ℝ) := by
  have h := (le_trans pass (p.q_upper hm.2.1 (slots a) a.1.val)).trans hm.2.2.2.1
  unfold radius at h
  linarith only [h]

lemma grid_cross (hm : room m c D ε x) (hJ : stepPay c D ≤ J)
    (hz : 0 ≤ Z) {z : Vec m} (hzz : ∀ i, 0 ≤ z i ∧ z i ≤ Z) :
    ∃ (a : GridTicket m c D ε J x) (w : ℝ),
      paid a ∧ 0 ≤ w ∧ w ≤ Z ∧
      ∀ i, (slots a i:ℝ)*w ≤ z i ∧ z i ≤ ((slots a i:ℝ)+1)*w := by
  classical
  have : NeZero m := ⟨hm.1.ne'⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm.1
  let F := (range (m+1)).filter fun N => ∃ (u : Fin m → ℕ) (w : ℝ),
    ∑ i, u i = N ∧ 0 ≤ w ∧
    (∀ i, (u i:ℝ)*w ≤ z i ∧ z i ≤ ((u i:ℝ)+1)*w) ∧
    quotaValue m c D ε x (speed m N c u) < radius m N
  have ne : F.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),fun _ => 0,Z,
      by simp,hz,fun i => by simpa using hzz i,?_⟩⟩
    unfold radius
    rw [Nat.cast_zero]
    exact ((p.q_upper hm.2.1 _ _).trans hm.2.2.2.1).trans_lt (by linarith)
  let N := F.max' ne
  obtain ⟨hN,u,w,hu,hw₀,hit,fail⟩ := mem_filter.mp (show N ∈ F from F.max'_mem ne)
  have hNm := mem_range.mp hN
  obtain ⟨l,v,hl,hv,hul,hit'⟩ := U6.extendComp (fun i => (hzz i).1)
    hu hw₀ hit (Nat.le_succ N)
  have pass : radius m (N+1) ≤ quotaValue m c D ε x (speed m (N+1) c l) := by
    by_contra! hf
    have nlt : ((N+1:ℕ):ℝ) < (m:ℝ)+1 := by
      unfold radius at hf
      linarith only [hf,p.q_lower hm l (N+1)]
    have mem : N+1 ∈ F := mem_filter.mpr
      ⟨mem_range.mpr (by exact_mod_cast nlt),l,v,hl,hv,hit',hf⟩
    exact (Nat.not_succ_le_self N) (F.le_max' _ mem)
  have hli (i) : l i ≤ N+1 :=
    (single_le_sum (f:=l) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hl
  let f : Fin m → Fin (N+1+1) := fun i => ⟨l i,Nat.lt_succ_of_le (hli i)⟩
  have mem : f ∈ keep m (N+1) c D ε J x := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,p.predecessor hm hJ hu hl hul fail⟩
  have vz : v ≤ Z := by
    by_contra! gt
    have Hall (i) : l i = 0 := by
      by_contra hn
      have hlo : (1:ℝ) ≤ l i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact gt.not_ge ((le_mul_of_one_le_left hv hlo).trans ((hit' i).1.trans (hzz i).2))
    simp [Hall] at hl
  exact ⟨⟨⟨N+1,Nat.succ_lt_succ hNm⟩,⟨f,mem⟩⟩,v,pass,hv,vz,hit'⟩

end GridParams

end ArcCost.Endpoint.MD
end
