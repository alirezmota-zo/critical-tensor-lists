import Scalar6Base

/-! A scalar quantitative gap valid on all nonnegative widths. -/
open Real Filter
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1400000

/-- Write r = 2 exp(-T)-1. The deviation controls the width and a
weighted width, including T arbitrarily large. -/
theorem widthGap6 {T : ℝ} (ht : 0 ≤ T) :
    let r := 2*exp (-T)-1
    |r| ≤ 1 ∧ |(1+r)*(T-log 2)| ≤ 2*|r| ∧ min 1 ((T-log 2)^2) ≤ 4*r^2 := by
  intro r
  let u := log 2
  have he : exp (u-T)=1+r := by
    rw [sub_eq_add_neg,exp_add,show exp u=2 from exp_log (by norm_num)]
    unfold r
    ring
  have hr : |r| ≤ 1 := by
    unfold r
    have h := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    exact abs_le.mpr ⟨by linarith [exp_pos (-T)], by linarith⟩
  have hp : 0 < 1+r := he ▸ exp_pos _
  have h0 : u-T ≤ r := by linarith [add_one_le_exp (u-T)]
  have h1 : (1+r)*(T-u) ≤ -r := by
    have e : (1+r)*exp (T-u) = 1 := by
      rw [← he,← exp_add,show u-T+(T-u)=0 by ring,exp_zero]
    linarith only [e,mul_le_mul_of_nonneg_left (add_one_le_exp (T-u)) hp.le]
  refine ⟨hr,?_⟩
  change |(1+r)*(T-u)| ≤ 2*|r| ∧ min 1 ((T-u)^2) ≤ 4*r^2
  constructor
  · rw [abs_mul,abs_of_pos hp]
    rcases le_total T u with h|h
    · have rp : 0 ≤ r := le_trans (sub_nonneg.mpr h) h0
      rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg rp]
      exact mul_le_mul (by linarith [(abs_le.mp hr).2]) (by linarith)
        (by linarith) (by norm_num)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact h1.trans (by linarith [neg_le_abs r,abs_nonneg r])
  · by_cases e : |r| ≤ 1/2
    · have l : |T-u| ≤ 2*|r| := by
        apply abs_le.mpr
        constructor
        · linarith [le_abs_self r,abs_nonneg r]
        · rcases le_total T u with h|h
          · linarith [abs_nonneg r]
          · linarith only [h1,neg_le_abs r,mul_le_mul_of_nonneg_right
              (show 1/2 ≤ 1+r by linarith [(abs_le.mp e).1]) (sub_nonneg.mpr h)]
      apply le_trans (min_le_right _ _)
      have t := pow_le_pow_left₀ (abs_nonneg _) l 2
      rw [sq_abs,mul_pow,sq_abs] at t
      linarith
    · apply le_trans (min_le_left _ _)
      have t := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/2 by norm_num) (le_of_not_ge e) 2
      rw [sq_abs] at t
      linarith

/-- The transform of the quadratic has the exact coefficient S² at the
winning width. All other widths are handled by a global linear error bound. -/
theorem quadraticGap6 {S T : ℝ} (hs : 0 ≤ S) (ht : 0 ≤ T) :
    let r := 2*exp (-T)-1
    (1-r^2)*S^2 - 32*|r| *(S+1) ≤
      4*exp (-T)*(poly6 S - exp (-T)*poly6 (S+T)) := by
  intro r
  let u := log 2
  let y := (1+r)*(T-u)
  have hu : 0 ≤ u := log_nonneg (by norm_num)
  have hu' : u ≤ 1 := by
    unfold u
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hu2 : u^2 ≤ 1 := by nlinarith
  have hr : |r| ≤ 1 := (widthGap6 ht).1
  have hy : |y| ≤ 2*|r| := (widthGap6 ht).2.1
  have i : 0 ≤ 1+r := by linarith [(abs_le.mp hr).1]
  have i' : 1+r ≤ 2 := by linarith [(abs_le.mp hr).2]
  have x : 2*r*(1+r)*(2*u*S+3*u^2) ≤ 2*|r| *2*(2*S+3) := by
    have z : 2*u*S+3*u^2 ≤ 2*S+3 := by nlinarith
    have a : r*(1+r) ≤ |r| *2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self r) i).trans
        (mul_le_mul_of_nonneg_left i' (abs_nonneg _))
    apply mul_le_mul _ z (by positivity) (by positivity)
    linarith
  have v : 2*(1+r)*y*(S+2*u) ≤ 2*2*(2*|r|)*(S+2) := by
    have z : S+2*u ≤ S+2 := by linarith
    have b : y ≤ 2*|r| := (le_abs_self _).trans hy
    apply mul_le_mul _ z (by positivity) (by positivity)
    have p := mul_le_mul_of_nonneg_left b i
    have q := mul_le_mul_of_nonneg_right i' (show 0 ≤ 2*|r| by positivity)
    linarith
  have k : y^2 ≤ 4*|r| := by
    have p := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at p
    nlinarith [abs_nonneg r]
  have id : 4*exp (-T)*(poly6 S - exp (-T)*poly6 (S+T)) =
      (1-r^2)*S^2 - 2*r*(1+r)*(2*u*S+3*u^2) - 2*(1+r)*y*(S+2*u)-y^2 := by
    unfold poly6 y u r
    ring
  rw [id]
  linarith only [x,v,k,mul_nonneg (abs_nonneg r) hs]

#print axioms widthGap6
#print axioms quadraticGap6
end ArcCost.Endpoint
end
