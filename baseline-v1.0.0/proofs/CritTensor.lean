import CritActual
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
/- The minimum and positivity argument follows PhysOperational.tensorCount. -/
theorem criticalCount (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2)
    : ∃ M : ℝ, 0 < M ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^5 ≤ (m:ℝ)^3 →
    ∀ (F : Type) [Field F] (U : Type) [Fintype U] [Nontrivial U]
      (A B C D : Fin m → U), SquareTree A B C D →
    let S := p.tensorSizes F A B C D a b ((x/m)^2)
    IsLeast S (sInf S) ∧ 0 < sInf S ∧
      |log (↑(sInf S) : ℝ) - center6 m + (1/2)*log x + rate6 p.c6*x -
         coeff p.c6 (physicalD p)*(x^2/m)| ≤ M := by
  obtain ⟨M,hM,h⟩ := critUniform p hk
  refine ⟨M,hM,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with m hm mp
  intro x hx hx5 F _ U _ _ A B C D tree
  dsimp only
  rw [p.tensorSizes_eq F H mp tree (sq_nonneg _)]
  have xp := zero_lt_one.trans_le hx
  have mi := Nat.sInf_mem (min6 mp (p.curve6 hk) (show 0 < (x/m)^2 by positivity))
  refine ⟨⟨mi,fun _ hx' => Nat.sInf_le hx'⟩,?_,?_⟩
  · obtain ⟨L,i,⟨cov⟩,eq⟩ := mi
    obtain ⟨l,_⟩ := cov.covers (fun _ => 0) (fun _ => ⟨le_rfl,p.Z_pos.le⟩)
    have : Nonempty L := ⟨l⟩
    rw [eq]
    exact Fintype.card_pos
  · exact hm x hx hx5


#print axioms criticalCount
end ArcCost.Endpoint.MD
end
