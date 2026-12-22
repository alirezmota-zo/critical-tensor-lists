import LScalar
/-!
A continuous fourth-order remainder from the circular arc identity.
No differentiability assumption beyond the packaged physical hypotheses.
-/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.CritLow
set_option maxHeartbeats 2000000

def fourth (p : Physical) (s : ℝ) :=
  (4*arcThird p s + (p.coeff6 s)^2) / (2*p.ξ*p.P)

lemma fourthExpansion (p : Physical) (hk : p.κ = 2) {s : ℝ}
    (hs : s ∈ Set.Icc 0 p.Z) :
    p.h s = 2*s+p.c6*s^2+physicalD p*s^3 + fourth p s*s^4 := by
  have hi := p.hξ
  have hp := p.P_pos
  have h2 := p.expansion6 hs
  rw [hk] at h2
  have h3 := arcThird_expansion p hk hs
  have ed : 2*p.ξ*p.P*arcThird p s=4*p.coeff6 s+(p.coeff6 s)^2*s :=
    mul_div_cancel₀ _ (by positivity)
  have ef : 2*p.ξ*p.P*fourth p s=4*arcThird p s+(p.coeff6 s)^2 :=
    mul_div_cancel₀ _ (by positivity)
  rw [h3]
  apply mul_left_cancel₀ (show 2*p.ξ*p.P ≠ 0 by positivity)
  linear_combination s^3 * ed - s^3 * physicalD_eq p - s^4 * ef + 4*s * (h3 - h2)

lemma fourthBound (p : Physical) (hk : p.κ = 2) :
    ∃ z A : ℝ, 0 < z ∧ z ≤ p.Z ∧ 0 ≤ A ∧ ∀ s ∈ Set.Icc 0 z,
      p.h s ≤ 2*s+p.c6*s^2+physicalD p*s^3 + A*s^4 := by
  have cont : ContinuousAt (fourth p) 0 := by
    unfold fourth
    exact ((continuousAt_const.mul (arcThird_cont p)).add (p.coeff6_cont.pow 2)).div_const _
  let A := |fourth p 0| + 1
  have h0 : fourth p 0 < A := by unfold A; linarith only [le_abs_self (fourth p 0)]
  obtain ⟨r,hr,hbound⟩ := Metric.eventually_nhds_iff.mp
    (cont.eventually (gt_mem_nhds h0))
  refine ⟨min p.Z (r/2),A,lt_min p.Z_pos (by positivity),min_le_left _ _,
    by unfold A; positivity,?_⟩
  intro s hs
  obtain ⟨hz,hu⟩ := le_min_iff.mp hs.2
  have hd : dist s 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    linarith
  have cmp : fourth p s < A := hbound hd
  rw [fourthExpansion p hk ⟨hs.1,hz⟩]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right cmp.le (pow_nonneg hs.1 _))

lemma physicalTrial (p : Physical) (hk : p.κ = 2) :
    ∀ᶠ q : ℝ in atTop, ∃ F, Trial p.Z p.h p.c6 (physicalD p)
      (2*slack q) PhysScalar.gam q F := by
  obtain ⟨z,A,hz,hzZ,hA,hu⟩ := fourthBound p hk
  exact sharpTrial hz hzZ hA hu

#print axioms physicalTrial
end ArcCost.Endpoint.MD.CritLow
end
