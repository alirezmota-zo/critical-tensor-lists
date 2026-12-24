import CritBuild
open Real Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000
variable {m K : ℕ} {Z c D ε J x t w : ℝ} {h : ℝ → ℝ}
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

lemma trimPredGeneral {u l : Fin m → ℕ} (hm : room m c D ε x)
    (hJ : stepPay c D + ε*(x^2/m) ≤ J)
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
  linarith only [g,fail,hJ]

lemma trimCrossGeneral (hm : room m c D ε x) (hJ : stepPay c D + ε*(x^2/m) ≤ J)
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
    ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,p.trimPredGeneral hm hJ hu hl hul fail⟩
  have vz : v ≤ Z := by
    by_contra! gt
    have Hall (i) : l i = 0 := by
      by_contra hn
      have hlo : (1:ℝ) ≤ l i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact gt.not_ge ((le_mul_of_one_le_left hv hlo).trans ((hit' i).1.trans (hzz i).2))
    simp [Hall] at hl
  exact ⟨⟨⟨N+1,Nat.succ_lt_succ hNm⟩,⟨f,mem⟩⟩,v,pass.trans (p.trimQuotaLe hm _ _),hv,vz,hit'⟩

lemma trimBuildGeneral {w₀ σ : ℝ} {C : ℕ} {T : Fin C → ℝ}
    (hz : 0 < Z) (hm : room m c D ε x)
    (hh : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+D*s^3 ≤ h s)
    (hw₀ : 0 < w₀) (fine : ∀ t, t ≤ w₀ → Fine c D ε t)
    (hsmall : 2*sqrt (3*c)*(x/m) ≤ c*(w₀/24)/4)
    (bk : Backup Z w₀ C σ T) (hs : 12*σ ≤ c*(w₀/24)^2)
    (hJ : stepPay c D + ε*(x^2/m) ≤ J)
    (hJ' : netFactor Z c D*m/sqrt x+C ≤ J*m/sqrt x) :
    ∃ (L : Type) (_ : Fintype L), Nonempty (Cover m L Z ((x/m)^2) h) ∧
      (Fintype.card L:ℝ) ≤ tightCount m c D J x *
        (J*m/sqrt x) := by
  classical
  choose n bound nets using fun a : TightTicket m c D J x => p.net_exists hz hm (p.injectTicket hm a)
  unfold BentNet at nets
  choose R hR fit using nets
  let L := Σ a : TightTicket m c D J x, Fin (n a) ⊕ Fin C
  refine ⟨L,inferInstance,?_,?_⟩
  · let lo : L → Vec m
      | ⟨a,.inl j⟩ => fun i => scaleBend c D ((slots (p.injectTicket hm a) i:ℝ)*R a j)
      | ⟨a,.inr j⟩ => fun i => (slots (p.injectTicket hm a) i:ℝ)*T j
    let hi : L → Vec m
      | ⟨a,.inl j⟩ => fun i => scaleBend c D (((slots (p.injectTicket hm a) i:ℝ)+1)*R a j) +
          ((slots (p.injectTicket hm a) i:ℝ)+1)*U6.radius m (pace (p.injectTicket hm a)) (x/m) (R a j)
      | ⟨a,.inr j⟩ => fun i => ((slots (p.injectTicket hm a) i:ℝ)+1)*(T j+σ)
    have hzero : 0 ≤ h 0 := by simpa using hh 0 le_rfl hz.le
    refine U6.discard hzero lo hi ?_ ?_
    · rintro ⟨a,j|j⟩ i
      · have r := (hR a j).1
        have low : 0 ≤ (slots (p.injectTicket hm a) i:ℝ)*R a j := by positivity
        exact ⟨p.map_nonneg low,(p.map_mono low
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) r)).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity)
            (U6.radius_nonneg _ _ _ r)))⟩
      · exact ⟨mul_nonneg (Nat.cast_nonneg _) (bk.nonneg j),
          mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right bk.pos.le)
            (bk.nonneg j) (by positivity)⟩
    · intro z hzz
      choose y hy eq using fun i => bend_inverse p.ha.le p.hk.le p.quartic_lo
        (hzz i).1 (hzz i).2
      obtain ⟨a,w,pass,hw,hwZ,hit⟩ := p.trimCrossGeneral hm hJ (by positivity : 0 ≤ 2*Z) hy
      rcases le_total w w₀ with small|big
      · obtain ⟨j,hj,hj'⟩ := fit a w hw hwZ
        have r := (hR a j).1
        have low (i : Fin m) : scaleBend c D ((slots (p.injectTicket hm a) i:ℝ)*R a j) ≤ z i :=
          (p.map_mono (by positivity)
            ((mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)).trans (hit i).1)).trans_eq (eq i)
        refine ⟨⟨a,.inl j⟩,p.bent_price hm hh pass r (fine _ (hj.trans small))
          (fun i => (low i).trans (hzz i).2),fun i => ⟨low i,?_⟩⟩
        exact (eq i).symm.le.trans (p.map_high r (Nat.cast_nonneg (slots (p.injectTicket hm a) i))
          (hy i) (hit i).2 hj hj')
      · obtain ⟨b,v,bpass,hv,hvZ,bhit⟩ := p.trimCrossGeneral hm hJ hz.le hzz
        have wide := p.large_width hm pass (fun i => (hy i).1) eq
          (fun i => (hit i).1) (b:=p.injectTicket hm b) (fun i => (bhit i).2) hw₀ big hv
        obtain ⟨j,hj,hj'⟩ := bk.hit v hv hvZ
        have low (i : Fin m) : (slots (p.injectTicket hm b) i:ℝ)*T j ≤ z i :=
          (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)).trans (bhit i).1
        have lb : w₀/24 ≤ T j := by linarith only [wide,hj',bk.close]
        exact ⟨⟨b,.inr j⟩,p.ordinary_price hm hh bpass hw₀ lb hsmall bk.pos.le hs
          (fun i => (low i).trans (hzz i).2),
          fun i => ⟨low i,(bhit i).2.trans (mul_le_mul_of_nonneg_left hj' (by positivity))⟩⟩
  · have point (a : TightTicket m c D J x) : (n a:ℝ)+C ≤ J*m/sqrt x :=
      (add_le_add (bound a) le_rfl).trans hJ'
    calc
      (Fintype.card L:ℝ) = ∑ a : TightTicket m c D J x, ((n a:ℝ)+C) := by
        simp only [L,Fintype.card_sigma,Fintype.card_sum,Fintype.card_fin,Nat.cast_sum,Nat.cast_add]
      _ ≤ ∑ _ : TightTicket m c D J x, J*m/sqrt x := sum_le_sum (fun a _ => point a)
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,card_tightTickets]

end GridParams
end ArcCost.Endpoint.MD
end
