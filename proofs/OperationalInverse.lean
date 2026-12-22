import Theorem6
open ArcCost ArcCost.Endpoint Real Filter
noncomputable section
namespace R6Audit

/-- Critical inversion stated for the true least operational excess in either test.
The same R and dimension cutoff work for every tree and every field in Type. -/
theorem operationalLogLog (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) :
    ∃ R : ℝ, ∀ᶠ m : ℕ in atTop, ∀ (F : Type) [Field F] (U : Type)
        [Fintype U] [Nontrivial U] (A B C D : Fin m → U), SquareTree A B C D →
      let admissible := {δ : ℝ | 0 ≤ δ ∧
        Fixed A B C D (fun _ => a) (fun _ => b) F (fun _ => p.ξ) (fun _ => p.ζ)
          (Fin (4^m)) (m*(p.C₀+δ))}
      let flexible := {δ : ℝ | 0 ≤ δ ∧
        Flexible A B C D (fun _ => a) (fun _ => b) F (fun _ => p.ξ) (fun _ => p.ζ)
          (Fin (4^m)) (m*(p.C₀+δ))}
      admissible = flexible ∧ IsLeast admissible (sInf admissible) ∧
      0 < sInf admissible ∧
      |4*log 2*sqrt (3*p.c6)*(m*sqrt (sInf admissible)) - log m + log (log m)| ≤ R := by
  obtain ⟨R,hR⟩ := p.logLog6 H hk
  refine ⟨R,?_⟩
  filter_upwards [hR,eventually_gt_atTop 0] with m h hm
  intro F _ U _ _ A B C D tree S T
  let E := p.excess a b m (Fin (4^m))
  obtain ⟨he,hi⟩ := p.implementation6 H hm (L:=4^m) (by positivity) F tree
  have eq : S = T := by
    ext δ
    exact and_congr_right fun hd => (hi δ hd).1.trans (hi δ hd).2.symm
  have best : IsLeast S E := by
    refine ⟨⟨he.le,(hi E he.le).1.mpr le_rfl⟩,?_⟩
    intro x hx
    exact (hi x hx.1).1.mp hx.2
  refine ⟨eq,?_⟩
  rw [best.csInf_eq]
  refine ⟨best,he,?_⟩
  rw [show 4*log 2*sqrt (3*p.c6) = 2*rate6 p.c6 by unfold rate6; ring]
  exact h

#print axioms operationalLogLog
end R6Audit
end
