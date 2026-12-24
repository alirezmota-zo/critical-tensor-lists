import Theorem6
/- Audit-only proof variant of R6 SharpPrice6, SharpLocal6 and SharpWindow6.
Keep the quadratic penalty instead of absorbing it into an absolute constant. -/
open ArcCost.Endpoint Real Filter Finset Topology
noncomputable section
namespace R6Audit
set_option maxHeartbeats 2400000
variable {m n N : ℕ} {u b x e q : ℝ}
lemma gridRetained (hx : 1 ≤ x) (hm : x ≤ m) :
    ∃ N n : ℕ, 0 < n ∧ n ≤ N ∧ (N:ℝ)^2 ≤ m ∧ (1/2)*log (m/x)-log 2 ≤ log n ∧
    ∀ k : Fin N, k.val < n → (1/(N:ℝ)*k.val)^2*x ≤ 4 := by
  have hp : 0 < x := by linarith
  have h : (1:ℝ) ≤ m := by nlinarith
  have mm : 1 ≤ (m:ℝ)/x := (one_le_div hp).mpr (by nlinarith)
  let N := ⌊sqrt m⌋₊
  have hN : 0 < N := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr h)
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have l : (N:ℝ) ≤ sqrt m := Nat.floor_le (sqrt_nonneg _)
  have r : sqrt m ≤ 2*N := by linarith [show sqrt m < N+1 from Nat.lt_floor_add_one _]
  have hi : (m:ℝ) ≤ 4*(N:ℝ)^2 := by
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg m),pow_le_pow_left₀ (sqrt_nonneg _) r 2]
  obtain ⟨n,hn,lo,_,lg⟩ := localSize6 mm
  have hs : (n:ℝ)^2 ≤ m := lo.trans (div_le_self (by positivity) hx)
  refine ⟨N,n,hn, Nat.le_floor ((Real.le_sqrt (by positivity) (by positivity)).mpr hs),
    ((sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mpr l).trans
      (Real.sq_sqrt (by positivity)).le,lg,?_⟩
  intro k hk
  have f : (k.val:ℝ)^2 ≤ (n:ℝ)^2 := by gcongr
  have y := ((le_div_iff₀ hp).mp (f.trans lo)).trans hi
  field_simp
  linarith only [y]

lemma priceRetained (hm : (0:ℝ) < m) (hx : 0 < x)
    (hb : 0 < b) (hu : 0 ≤ u) (hu' : u^2*x ≤ 4) (he : 0 < e)
    (hq : q=(b+u)*(m/x)) :
    m*(q*(x/m)^2+(b^2+e/q)/q) ≤ 2*b*x + (4/b+e*(x^2/m)/b^2) := by
  have hp : 0 < b+u := by positivity
  have eq : m*(q*(x/m)^2+(b^2+e/q)/q) =
      2*b*x+(u^2*x/(b+u)+e*(x^2/m)/(b+u)^2) := by
    rw [hq]
    field_simp
    ring
  rw [eq]
  apply add_le_add le_rfl
  apply add_le_add
  · gcongr
    linarith
  · gcongr
    linarith


variable {L : Type} [Fintype L] {Z γ β K c D z : ℝ} {h : ℝ → ℝ}
lemma pressureRetained (C : Cover m L Z ((x/m)^2) h) (hz : 0 < Z)
    (hm : (0:ℝ) < m) (hx : 0 < x) (hb : 0 < b) (he : 0 < β)
    (hn : 0 < n) (hn' : n ≤ N) (hK : 0 < K)
    (sub : ∀ k : Fin N, k.val < n → (1/(N:ℝ)*k.val)^2*x ≤ 4)
    (dense : ∀ s t : Vec m, ∑ k : Fin N, exp (-γ*stress s t (price6 1 b (m/x) k)) ≤ K)
    (tr : ∀ q : ℝ, b*(m/x) ≤ q → ∃ F,
      Trial6 Z h q γ (β/q) (b^2+2*(b^2)^2/q) F) :
    m*log 4 - 2*b*x + log n - (4/b+(2*(b^2)^2+β)*(x^2/m)/b^2+log K) ≤
      log (Fintype.card L) := by
  let e := 2*(b^2)^2+β
  have he' : 0 < e := by unfold e; positivity
  let X := m*log 4 - (2*b*x + (4/b+e*(x^2/m)/b^2))
  let J : Finset (Fin N) := univ.map ⟨Fin.castLE hn',Fin.castLE_injective hn'⟩
  have cJ : J.card = n := by simp [J]
  let S (k : Fin N) (j : L) :=
    exp (-γ*stress (C.lo j) (C.hi j) (price6 1 b (m/x) k))
  have press (k : Fin N) (hk : k ∈ J) : exp X ≤ ∑ j, S k j := by
    have hval : k.val < n := by
      obtain ⟨i,_,rfl⟩ := mem_map.mp hk
      exact i.isLt
    let q := price6 1 b (m/x) k
    obtain ⟨F,T⟩ := tr q (bounds6 (b:=b) zero_lt_one (div_pos hm hx) k).1
    have g := priceRetained hm hx hb (by positivity) (sub k hval) he' (q:=q) rfl
    refine le_trans (exp_le_exp.mpr ?_) (pressure6 C hz T)
    rw [show b^2+2*(b^2)^2/q+β/q=b^2+e/q by unfold e; ring]
    exact sub_le_sub_left g _
  have hy (j : L) : ∑ k ∈ J, S k j ≤ K :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun k _ _ => (exp_pos _).le)).trans
      (dense (C.lo j) (C.hi j))
  have t := calc
    ∑ _ ∈ J, exp X ≤ ∑ k ∈ J, ∑ j, S k j := sum_le_sum press
    _ = ∑ j, ∑ k ∈ J, S k j := sum_comm
    _ ≤ ∑ _ : L, K := sum_le_sum (fun j _ => hy j)
  simp only [sum_const,cJ,card_univ,nsmul_eq_mul] at t
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hpL : 0 < (Fintype.card L:ℝ) :=
    pos_of_mul_pos_left ((mul_pos hp (exp_pos X)).trans_le t) hK.le
  have hlt := log_le_log (mul_pos hp (exp_pos X)) t
  rw [log_mul hp.ne' (exp_pos X).ne',log_mul hpL.ne' hK.ne',log_exp] at hlt
  unfold X e at hlt
  linarith only [hlt]

theorem lowerRetained (H : Curved6 Z c h) (hd : 0 < D) (hz : 0 < z)
    (hh : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3) :

    ∃ t A B : ℝ, 0 < t ∧ 0 < B ∧ ∀ (m : ℕ) (x : ℝ), 1 ≤ x → x ≤ t*m →
      m*log 4 + (1/2)*log (m/x) - rate6 c*x - A - B*(x^2/m) ≤
      countLog Z h m ((x/m)^2) := by
  obtain ⟨b,γ,β,hb,hg,he,bc,T⟩ := sharpTrials6 H hd hz hh
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 T
  obtain ⟨K,hK,F⟩ := dense6 zero_lt_one hb hg
  let z₀ := max Q b
  have zb : b ≤ z₀ := le_max_right _ _
  have zp : 0 < z₀ := hb.trans_le zb
  refine ⟨b/z₀,4/b+log K+log 2,(2*(b^2)^2+β)/b^2,by positivity,by positivity,?_⟩
  intro m x hx hu
  have xp : 0 < x := by linarith
  have xm : x ≤ m := hu.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg m) ((div_le_one zp).mpr zb))
  have mp := xp.trans_le xm
  have hm : 0 < m := by exact_mod_cast mp
  have ht : Q ≤ b*(m/x) := by
    refine (le_max_left Q b).trans ?_
    rw [← mul_div_assoc,le_div_iff₀ xp]
    rw [div_mul_eq_mul_div] at hu
    rw [mul_comm z₀]
    exact (le_div_iff₀ zp).mp hu
  obtain ⟨N,n,hn,hn',hN,hs,g⟩ := gridRetained hx xm
  obtain ⟨L,i,⟨C⟩,eq⟩ := Nat.sInf_mem (min6 hm H (show 0 < (x/m)^2 by positivity))
  have a := pressureRetained C H.length mp xp hb he hn hn' hK g
    (F hN (div_pos mp xp)) (fun q h => hQ q (ht.trans h))
  rw [countLog,eq,bc]
  rw [div_mul_eq_mul_div (2*(b^2)^2+β)]
  linarith only [a,hs]

#print axioms lowerRetained
end R6Audit
end
