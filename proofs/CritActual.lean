import CritResult
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000
/- Operational quantifiers and implementation argument adapted from the audit's Certified.lean. -/
theorem criticalActual (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2)
     :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ m : ℕ in atTop, ∀ (F : Type) [Field F] (U : Type)
      [Fintype U] [Nontrivial U] (A B C D : Fin m → U), SquareTree A B C D →
      let L := scaled p 1
      let S := {δ : ℝ | 0 ≤ δ ∧ Fixed A B C D (fun _ => a) (fun _ => b) F
        (fun _ => p.ξ) (fun _ => p.ζ) (Fin (L m)) (m*(p.C₀+δ))}
      let T := {δ : ℝ | 0 ≤ δ ∧ Flexible A B C D (fun _ => a) (fun _ => b) F
        (fun _ => p.ξ) (fun _ => p.ζ) (Fin (L m)) (m*(p.C₀+δ))}
      let r := rate6 p.c6 * (m * sqrt (sInf S)) - loss6 L m
      S = T ∧ IsLeast S (sInf S) ∧ 0 < sInf S ∧
      |r + log (log m)/4| ≤ M ∧ r < 0 := by
  obtain ⟨M,hM,est⟩ := criticalResidual p H hk
  refine ⟨M,hM,?_⟩
  have hp : ∀ᶠ m : ℕ in atTop, 0 < scaled p 1 m :=
    (budgetData (mul_pos zero_lt_one (bitsPos p hk))).1
  filter_upwards [eventually_gt_atTop 0, hp, est] with m hm hl hbound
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
  exact ⟨eq,best,he,hbound⟩

open IndependentR4
theorem critical34 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      let r := rate6 examplePrice.c6*(m*sqrt (examplePrice.E6 3 4 (scaled examplePrice 1) m)) -
        loss6 (scaled examplePrice 1) m
      |r + log (log m)/4| ≤ C ∧ r < 0 :=
  criticalResidual examplePrice match34 price99.2

#print axioms criticalActual
#print axioms critical34
end ArcCost.Endpoint.MD
end
