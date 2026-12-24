import GeneralCubicInverse
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2200000
theorem actualInverseGeneralCubic {B0 : ℝ} (hB0 : 1 ≤ B0) (p : Physical)
    {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) :
    ∃ M S₀ : ℝ, 0 < M ∧ 0 < S₀ ∧ ∀ᶠ m : ℕ in atTop,
      ∀ L : ℕ → ℕ, 0 < L m → S₀ ≤ loss6 L m → (loss6 L m)^3 ≤ B0*(m:ℝ)^2 →
      ∀ (F : Type) [Field F] (U : Type) [Fintype U] [Nontrivial U]
        (A B C D : Fin m → U), SquareTree A B C D →
      let S := {δ : ℝ | 0 ≤ δ ∧ Fixed A B C D (fun _ => a) (fun _ => b) F
        (fun _ => p.ξ) (fun _ => p.ζ) (Fin (L m)) (m*(p.C₀+δ))}
      let T := {δ : ℝ | 0 ≤ δ ∧ Flexible A B C D (fun _ => a) (fun _ => b) F
        (fun _ => p.ξ) (fun _ => p.ζ) (Fin (L m)) (m*(p.C₀+δ))}
      S = T ∧ IsLeast S (sInf S) ∧ 0 < sInf S ∧
      |rate6 p.c6*(m*sqrt (sInf S))-loss6 L m
        - (coeff p.c6 (physicalD p))/(rate6 p.c6)^2*(loss6 L m)^2/m
        + log (loss6 L m/rate6 p.c6)/2| ≤ M := by
  obtain ⟨M,S₀,hM,hS₀,est⟩ := inverseGeneralCubic hB0 p H hk
  refine ⟨M,S₀,hM,hS₀,?_⟩
  filter_upwards [eventually_gt_atTop 0,est] with m hm hb
  intro L hl hs hc F _ U _ _ A B C D tree S T
  let E := p.excess a b m (Fin (L m))
  obtain ⟨he,hi⟩ := p.implementation6 H hm hl F tree
  have eq : S = T := by
    ext δ
    exact and_congr_right fun hδ => (hi δ hδ).1.trans (hi δ hδ).2.symm
  have best : IsLeast S E := by
    refine ⟨⟨he.le,(hi E he.le).1.mpr le_rfl⟩,?_⟩
    intro δ h
    exact (hi δ h.1).1.mp h.2
  rw [best.csInf_eq]
  exact ⟨eq,best,he,hb L hl hs hc⟩
#print axioms actualInverseGeneralCubic
end ArcCost.Endpoint.MD
end
