import Moving6
open Real Filter Finset Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 2100000
variable {m n N : ℕ} {u b x e q : ℝ}

lemma localSize6 {y : ℝ} (hy : 1 ≤ y) :
    ∃ k : ℕ, 0 < k ∧ (k:ℝ)^2 ≤ y ∧ y ≤ 4*(k:ℝ)^2 ∧
      (1/2)*log y-log 2 ≤ log k := by
  let k := ⌊sqrt y⌋₊
  have hk : 0 < k := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hy)
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < y := by linarith
  have l : (k:ℝ) ≤ sqrt y := Nat.floor_le (sqrt_nonneg _)
  have r : sqrt y ≤ 2*k := by linarith [show sqrt y < k+1 from Nat.lt_floor_add_one _]
  have a := Real.sq_sqrt hp.le
  refine ⟨k,hk,((sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mpr l).trans a.le,?_,?_⟩
  · nlinarith only [a,pow_le_pow_left₀ (sqrt_nonneg _) r 2]
  · have f := log_le_log (by positivity : 0 < sqrt y) r
    rw [log_sqrt hp.le,log_mul (by norm_num) (by positivity)] at f
    linarith

lemma localGrid6 (hx : 1 ≤ x) (hm : x^2 ≤ m) :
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

lemma optimizePrice6 (hm : (0:ℝ) < m) (hx : 0 < x) (hx' : x^2 ≤ m)
    (hb : 0 < b) (hu : 0 ≤ u) (hu' : u^2*x ≤ 4) (he : 0 < e)
    (hq : q=(b+u)*(m/x)) :
    m*(q*(x/m)^2+(b^2+e/q)/q) ≤ 2*b*x + (4/b+e/b^2) := by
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
  · have h : e*(x^2/m) ≤ e := mul_le_of_le_one_right he.le ((div_le_one hm).mpr hx')
    gcongr
    linarith

lemma sourceSharp6 {A : ℝ} (ha : 0 < A) (hq : 2*A ≤ q) :
    exp (-(A+2*A^2/q)/q) ≤ 1-A/q := by
  have p : 0 < q := by linarith
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have pos : 0 ≤ 1-A/q := sub_nonneg.mpr ((div_le_one p).mpr (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) pos)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg A)]
#print axioms optimizePrice6
#print axioms sourceSharp6
end ArcCost.Endpoint
end
