import Scalar6Gap
open Real Filter
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1600000

/-- An explicit trade of scalar slack for curvature.
This also specifies a uniform lower threshold on the price. -/
theorem squareLoss6 {C c q γ ε S r d : ℝ} (hc : 0 < c) (hC : c < C)
    (hg : 0 < γ) (eq : 16*γ*C = C-c) (he : 0 < ε)
    (hq : 0 < q) (qs : C*S^2 ≤ q) (hr : |r| ≤ 1)
    (hd : d ≤ 4*r^2) (big : 128*C^2 ≤ γ*min (8*γ*C) ε*q) :
    c*S^2 - ε + q*γ*d ≤ q*r^2 + C*((1-r^2)*S^2-32*|r| *(S+1)) := by
  have cp := hc.trans hC
  let M := min (8*γ*C) ε
  have hp : 0 < M := lt_min (by positivity) he
  have hm : M ≤ 8*γ*C := min_le_left _ _
  have me : M ≤ ε := min_le_right _ _
  have small : 8*γ ≤ 1 := by
    apply le_of_mul_le_mul_right _ cp
    linarith
  have u : 32*C*|r| *(S+1) ≤ 4*γ*q*r^2+8*γ*C*S^2+ε := by
    have v : 128*C^2 ≤ γ*M*q := big
    have d1 := sq_nonneg (16*C*|r| - M*S)
    have d2 := sq_nonneg (16*C*|r| - M)
    have s1 := mul_le_mul_of_nonneg_right v (sq_nonneg |r|)
    have s2 := mul_le_mul_of_nonneg_left hm (mul_nonneg hp.le (sq_nonneg S))
    have s3 := mul_le_mul_of_nonneg_left me hp.le
    apply le_of_mul_le_mul_left _ hp
    rw [← sq_abs r]
    linarith only [d1,d2,s1,s2,s3]
  have hr' : r^2 ≤ 1 := by
    have t := pow_le_pow_left₀ (abs_nonneg r) hr 2
    rw [sq_abs,one_pow] at t
    exact t
  have l : 8*γ*q*r^2+8*γ*C*S^2 ≤ q*r^2+C*(1-r^2)*S^2-c*S^2 := by
    have a := mul_nonneg (mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr qs)) (sq_nonneg r)
    have b := mul_nonneg (mul_nonneg (mul_nonneg hg.le cp.le) (sq_nonneg S)) (sub_nonneg.mpr hr')
    linarith only [a,b,congrArg (fun x => x*S^2) eq]
  linarith only [u,l,mul_le_mul_of_nonneg_left hd (mul_nonneg hq.le hg.le)]


/-- Uniform exponential envelope before multiplication by the location factor.
The right side uses only the smaller coefficient c. -/
theorem rawGap6 {C c q γ ε S T : ℝ} (hc : 0 < c) (hC : c < C)
    (hg : 0 < γ) (eq : 16*γ*C = C-c) (he : 0 < ε)
    (hq : 0 < q) (qs : C*S^2 ≤ q) (hs : 0 ≤ S) (ht : 0 ≤ T)
    (big : 128*C^2 ≤ γ*min (8*γ*C) ε*q) :
    4*exp (-T)*((1-C/q*poly6 S) - exp (-T)*(1-C/q*poly6 (S+T))) ≤
      exp ((ε-c*S^2)/q - γ*min 1 ((T-log 2)^2)) := by
  have g := quadraticGap6 hs ht
  have w := widthGap6 ht
  dsimp only at g w
  have s := squareLoss6 hc hC hg eq he hq qs w.1 w.2.2 big
  have sg := mul_le_mul_of_nonneg_left g (hc.trans hC).le
  apply le_trans _ (add_one_le_exp _)
  field_simp
  linarith only [s,sg]

#print axioms squareLoss6
#print axioms rawGap6
end ArcCost.Endpoint
end
