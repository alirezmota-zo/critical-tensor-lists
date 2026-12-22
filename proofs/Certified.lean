import PhysMain
import AuditBridge

open Real Filter Topology ArcCost ArcCost.Endpoint ArcCost.Endpoint.MD
noncomputable section
namespace PhysicalReferee
set_option maxHeartbeats 2100000

/-- The count in the limit may require both endpoints inside the cube. -/
theorem clippedCount (p : Physical) (hk : p.κ = 2) (X : ℕ → ℝ) (hg : Regime X) :
    Tendsto (fun m : ℕ =>
      (log (↑(sInf (R6Audit.boundedSizes p.Z p.h m ((X m / m)^2))) : ℝ)
        - center6 m + (1/2)*log (X m) + rate6 p.c6 * X m) / ((X m)^2/m))
      atTop (𝓝 (coeff p.c6 (physicalD p))) := by
  simpa only [R6Audit.clipSizes p.Z_pos.le, dev, Wide.err, countLog] using
    physical p hk X hg

/-- Identifying the calibration without the curvature scale. -/
theorem calibration (p : Physical) (hk : p.κ = 2) :
    criticalBits p ^ 2 * (38 * log 2 - 11 -
      13 * log 2 * (p.d ^ 2 / (p.P ^ 2 + p.d ^ 2))) = 9 := by
  have hc := p.c6_pos
  have hp := positive p hk
  have hu : 0 < log 2 := by positivity
  rw [← physicalD_ratio p hk]
  unfold criticalBits rate6
  rw [div_pow, mul_pow, mul_pow, mul_pow, sq_sqrt hp.le, sq_sqrt (by positivity : 0 ≤ 3*p.c6)]
  field_simp
  unfold coeff
  field_simp
  ring

/-- The signed law for the infimum over actual fixed-profile schemes.
    All fields and trees occur after the eventual quantifier. -/
theorem actual (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2)
    {j ε : ℝ} (hj : 0 < j) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (F : Type) [Field F] (U : Type)
      [Fintype U] [Nontrivial U] (A B C D : Fin m → U), SquareTree A B C D →
      let L := scaled p j
      let S := {δ : ℝ | 0 ≤ δ ∧ Fixed A B C D (fun _ => a) (fun _ => b) F
        (fun _ => p.ξ) (fun _ => p.ζ) (Fin (L m)) (m*(p.C₀+δ))}
      let T := {δ : ℝ | 0 ≤ δ ∧ Flexible A B C D (fun _ => a) (fun _ => b) F
        (fun _ => p.ξ) (fun _ => p.ζ) (Fin (L m)) (m*(p.C₀+δ))}
      let r := rate6 p.c6 * (m * sqrt (sInf S)) - loss6 L m
      S = T ∧ IsLeast S (sInf S) ∧ 0 < sInf S ∧
      |r / log (loss6 L m) - (j^2-1)/2| < ε ∧
      (j < 1 → r < 0) ∧ (1 < j → 0 < r) := by
  have est := Metric.tendsto_nhds.mp (universal p H hk hj) ε hε
  have hp : ∀ᶠ m : ℕ in atTop, 0 < scaled p j m :=
    (budgetData (mul_pos hj (bitsPos p hk))).1
  filter_upwards [eventually_gt_atTop 0, hp, est, signs p H hk hj] with m hm hl hbound hsgn
  intro F _ U _ _ A B C D tree L S T r
  let E := p.excess a b m (Fin (L m))
  obtain ⟨he,hi⟩ := p.implementation6 H hm hl F tree
  have eq : S = T := by
    ext δ
    exact and_congr_right fun hδ => (hi δ hδ).1.trans (hi δ hδ).2.symm
  have best : IsLeast S E := by
    refine ⟨⟨he.le,(hi E he.le).1.mpr le_rfl⟩,?_⟩
    intro δ h
    exact (hi δ h.1).1.mp h.2
  unfold r
  rw [best.csInf_eq]
  rw [Real.dist_eq] at hbound
  exact ⟨eq,best,he,hbound,fun h => sub_neg.mpr (hsgn.1 h),
    fun h => sub_pos.mpr (hsgn.2 h)⟩

/-- The residual would be shifted up by one under the alternate centering. -/
theorem recenter {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun m : ℕ =>
        (loss6 (budget ρ) m - (m*log 4 - log (budget ρ m))) /
           log (loss6 (budget ρ) m)) atTop (𝓝 1) := by
  have h := (budgetLog hρ).inv₀ (by norm_num)
  have t := h.const_mul (1/2)
  rw [show (1:ℝ)/2 * (1/2)⁻¹ = 1 by norm_num] at t
  refine t.congr' (Eventually.of_forall fun m => ?_)
  rw [inv_div]
  unfold loss6 center6
  ring

#print axioms clippedCount
#print axioms calibration
#print axioms actual
#print axioms recenter
end PhysicalReferee
end
