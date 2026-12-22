import CritSteps
/-! The last failing trimmed quota constructs a counted ticket and pays the old price.
Adapted from the Physical v1 grid proof, with the crossing and step estimates changed. -/
open Real Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000

variable {m K : ℕ} {Z c D ε J x t w : ℝ} {h : ℝ → ℝ}


abbrev TightTicket (m : ℕ) (c D J x : ℝ) :=
  Σ j : Fin (m+2), ↥(tight m j.val c D J x)

lemma card_tightTickets (m : ℕ) (c D J x : ℝ) :
    (Fintype.card (TightTicket m c D J x) : ℝ) =
      tightCount m c D J x := by
  simp only [TightTicket,tightCount,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum]
  exact Fin.sum_univ_eq_sum_range (fun K => ((tight m K c D J x).card : ℝ)) _

namespace GridParams
variable (p : GridParams c D ε)
include p

private lemma trimBound {v z : ℝ} (hm : 0 < m) (hx : 1 ≤ x) (hxm : x ≤ m)
    (hv : sqrt (qa c) ≤ v) (hz : sqrt (qa c) ≤ z)
    (gap : z^2-v^2 ≤ 10*c/x) :
    quotaValue m c D ε x z - quotaValue m c D ε x v + 1 ≤ stepPay c D := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hx' := zero_lt_one.trans_le hx
  have ha := p.ha
  have hc := p.hc
  have hk := p.hk
  have vp := (sqrt_pos_of_pos ha).trans_le hv
  have zp := (sqrt_pos_of_pos ha).trans_le hz
  have linear : z-v ≤ 10*c/sqrt (qa c)/x := by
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
      130*cubic c D*c/(qa c)^2/x := by
    calc
      _ = 13*cubic c D*(z^2-v^2)/(v^2*z^2) := by
        unfold payBack
        field_simp
        ring
      _ ≤ (13*cubic c D*(10*c/x))/(qa c)^2 := by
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
  have lin := mul_le_mul_of_nonneg_right linear hx'.le
  rw [div_mul_cancel₀ _ hx'.ne'] at lin paid
  simp only [div_eq_mul_inv] at paid lin ⊢
  linarith only [paid,lin]

lemma trimPred {u l : Fin m → ℕ} (hm : room m c D ε x)
    (hJ : stepPay c D + 1 ≤ J) (he : ε*(x^2/m) ≤ 1)
    (hu : ∑ i, u i = K) (hl : ∑ i, l i = K+1) (hul : ∀ i, u i ≤ l i)
    (fail : quotaValue m c D ε x (trimSpeed m K c (x/m) u) < radius m K) :
    let v := trimSpeed m (K+1) c (x/m) l
    2*x*v - 13*cubic c D/v^2*(x^2/m) - J ≤ radius m (K+1) := by
  have hx := zero_lt_one.trans_le hm.2.1
  have hd : 0 ≤ x/m := by positivity
  have g := p.trimBound hm.1 hm.2.1 hm.2.2.1 (p.speedTrimLo hm.1 hd K u)
    (p.speedTrimLo hm.1 hd (K+1) l) (p.trimSquareStep hm hu hl hul)
  dsimp only
  unfold quotaValue payBack at g fail
  unfold radius at fail ⊢
  push_cast
  linarith only [g,fail,hJ,he]

lemma trimQuotaLe (hm : room m c D ε x) (u : Fin m → ℕ) (K : ℕ) :
    quotaValue m c D ε x (trimSpeed m K c (x/m) u) ≤
      quotaValue m c D ε x (speed m K c u) := by
  have hx := zero_lt_one.trans_le hm.2.1
  have hd : 0 ≤ x/m := by positivity
  have hq := p.speedTrimHi hd m K u
  have hp := (sqrt_pos_of_pos p.ha).trans_le (p.speedTrimLo hm.1 hd K u)
  have hk := p.hk
  exact sub_le_sub (mul_le_mul_of_nonneg_left hq (by positivity))
    (mul_le_mul_of_nonneg_right (add_le_add
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp)
        (pow_le_pow_left₀ hp.le hq 2)) le_rfl) (by positivity))

lemma trimQuotaHi (hm : room m c D ε x) (u : Fin m → ℕ) (K : ℕ) :
    quotaValue m c D ε x (trimSpeed m K c (x/m) u) ≤ 2*x*sqrt (3*c) :=
  (p.trimQuotaLe hm u K).trans (p.q_upper hm.2.1 u K)

lemma trimQuotaLo (hm : room m c D ε x) (u : Fin m → ℕ) (K : ℕ) :
    0 ≤ quotaValue m c D ε x (trimSpeed m K c (x/m) u) := by
  have hx := zero_lt_one.trans_le hm.2.1
  have hl := p.speedTrimLo hm.1 (show 0 ≤ x/m by positivity) K u
  have g := (mul_le_mul_of_nonneg_right (p.pay_upper hl) (by positivity : 0 ≤ x/m)).trans
    hm.2.2.2.2
  unfold quotaValue
  simp only [div_eq_mul_inv] at g hl ⊢
  linarith only [mul_le_mul_of_nonneg_left (g.trans hl) hx.le,
    mul_nonneg hx.le ((sqrt_nonneg _).trans hl)]

/-- The old filter with the dummy allowance m accepts all compositions in
range. Its only use is transporting price and mesh lemmas, never counting. -/
def injectTicket (hm : room m c D ε x) (a : TightTicket m c D J x) :
    GridTicket m c D ε m x := by
  refine ⟨a.1,⟨a.2.val,mem_filter.mpr ⟨(mem_filter.mp a.2.property).1,?_⟩⟩⟩
  have hx := zero_lt_one.trans_le hm.2.1
  have g := (p.q_upper (m:=m) hm.2.1 (fun i => (a.2.val i).val) a.1.val).trans hm.2.2.2.1
  have b : (a.1.val:ℝ) ≤ m+1 := by exact_mod_cast Nat.le_of_lt_succ a.1.isLt
  change quotaValue m c D ε x (speed m a.1.val c (fun i => (a.2.val i).val)) -
    (m:ℝ)*(1+x/sqrt m) ≤ radius m a.1.val
  unfold radius
  linarith only [b,g,Nat.cast_nonneg (α:=ℝ) m,show 0 ≤ (m:ℝ)*(x/sqrt m) by positivity]

lemma trimCross (hm : room m c D ε x) (hJ : stepPay c D + 1 ≤ J) (he : ε*(x^2/m) ≤ 1)
    (hz : 0 ≤ Z) {z : Vec m} (hzz : ∀ i, 0 ≤ z i ∧ z i ≤ Z) :
    ∃ (a : TightTicket m c D J x) (w : ℝ),
      paid (p.injectTicket hm a) ∧ 0 ≤ w ∧ w ≤ Z ∧
      ∀ i, (slots (p.injectTicket hm a) i:ℝ)*w ≤ z i ∧ z i ≤ ((slots (p.injectTicket hm a) i:ℝ)+1)*w := by
  classical
  have : NeZero m := ⟨hm.1.ne'⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm.1
  let F := (range (m+1)).filter fun N => ∃ (u : Fin m → ℕ) (w : ℝ),
    ∑ i, u i = N ∧ 0 ≤ w ∧
    (∀ i, (u i:ℝ)*w ≤ z i ∧ z i ≤ ((u i:ℝ)+1)*w) ∧
    quotaValue m c D ε x (trimSpeed m N c (x/m) u) < radius m N
  have ne : F.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),fun _ => 0,Z,
      by simp,hz,fun i => by simpa using hzz i,?_⟩⟩
    unfold radius
    rw [Nat.cast_zero]
    exact ((p.trimQuotaHi hm _ _).trans hm.2.2.2.1).trans_lt (by linarith)
  let N := F.max' ne
  obtain ⟨hN,u,w,hu,hw₀,hit,fail⟩ := mem_filter.mp (show N ∈ F from F.max'_mem ne)
  have hNm := mem_range.mp hN
  obtain ⟨l,v,hl,hv,hul,hit'⟩ := U6.extendComp (fun i => (hzz i).1)
    hu hw₀ hit (Nat.le_succ N)
  have pass : radius m (N+1) ≤ quotaValue m c D ε x (trimSpeed m (N+1) c (x/m) l) := by
    by_contra! hf
    have nlt : ((N+1:ℕ):ℝ) < (m:ℝ)+1 := by
      unfold radius at hf
      linarith only [hf,p.trimQuotaLo hm l (N+1)]
    have mem : N+1 ∈ F := mem_filter.mpr
      ⟨mem_range.mpr (by exact_mod_cast nlt),l,v,hl,hv,hit',hf⟩
    exact (Nat.not_succ_le_self N) (F.le_max' _ mem)
  have hli (i) : l i ≤ N+1 :=
    (single_le_sum (f:=l) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hl
  let f : Fin m → Fin (N+1+1) := fun i => ⟨l i,Nat.lt_succ_of_le (hli i)⟩
  have mem : f ∈ tight m (N+1) c D J x := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,p.trimPred hm hJ he hu hl hul fail⟩
  have vz : v ≤ Z := by
    by_contra! gt
    have Hall (i) : l i = 0 := by
      by_contra hn
      have hlo : (1:ℝ) ≤ l i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact gt.not_ge ((le_mul_of_one_le_left hv hlo).trans ((hit' i).1.trans (hzz i).2))
    simp [Hall] at hl
  exact ⟨⟨⟨N+1,Nat.succ_lt_succ hNm⟩,⟨f,mem⟩⟩,v,pass.trans (p.trimQuotaLe hm _ _),hv,vz,hit'⟩

end GridParams

end ArcCost.Endpoint.MD
end

