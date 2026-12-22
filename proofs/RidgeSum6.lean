import ScalarTiny6

/-! A one-sided dyadic sum. The potential has matching branches at 1.
The bound 3 corresponds to both geometric tails and a central value 1. -/
open Finset
noncomputable section
namespace ArcCost.Endpoint

private def ridgePotential6 (w : ℝ) := if w ≤ 1 then 3-w else 2/w

private lemma ridgeStep6 {w : ℝ} :
    ridge6 w + ridgePotential6 (2*w) ≤ ridgePotential6 w := by
  unfold ridgePotential6 ridge6
  by_cases h : w ≤ 1
  · rw [ite_eq_left h]
    by_cases h' : 2*w ≤ 1
    · rw [ite_eq_left h']
      linarith only [min_le_left w (1/w)]
    · have hp : 0 < w := by linarith
      rw [ite_eq_right h',show 2/(2*w) = 1/w by field_simp]
      have hcross : 1/w ≤ 3-2*w := by
        rw [div_le_iff₀ hp]
        nlinarith [mul_nonneg (show 0 ≤ 2*w-1 by linarith) (sub_nonneg.mpr h)]
      linarith only [hcross,min_le_left w (1/w)]
  · have h' : ¬ 2*w ≤ 1 := by linarith
    have hp : 0 < w := by linarith
    rw [ite_eq_right h,ite_eq_right h',show 2/(2*w) = 1/w by field_simp]
    linarith only [min_le_right w (1/w),show 2/w = 1/w+1/w by ring]

private lemma ridgeSumPotential6 {w : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    ∑ i ∈ range n, ridge6 (2^i*w) ≤ ridgePotential6 w := by
  induction n generalizing w with
  | zero =>
    rw [sum_range_zero,ridgePotential6]
    split
    · linarith
    · positivity
  | succ n ih =>
    rw [sum_range_succ',pow_zero,one_mul,add_comm]
    simp only [pow_succ,mul_assoc]
    exact (add_le_add_right (ih (show 0 ≤ 2*w by positivity)) _).trans (ridgeStep6 (w:=w))

theorem ridgeSumSharp6 {w : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    ∑ i ∈ range n, ridge6 (2^i*w) ≤ 3 := by
  apply (ridgeSumPotential6 hw n).trans
  unfold ridgePotential6
  split
  · linarith
  · rw [div_le_iff₀ (by linarith : 0 < w)]
    linarith

theorem ridgeSum6 {w : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    ∑ i ∈ range n, ridge6 (2^i*w) ≤ 4 :=
  (ridgeSumSharp6 hw n).trans (by norm_num)

#print axioms ridgeSumSharp6
#print axioms ridgeSum6
end ArcCost.Endpoint
end
