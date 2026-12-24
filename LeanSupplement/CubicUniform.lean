import CubicUpper
import CubicLower
import CritTensor
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
theorem critUniformSmallCubic (p : Physical) (hk : p.κ = 2) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ,
      1 ≤ x → x^3 ≤ θ*(m:ℝ)^2 →
      |Wide.err p.Z p.h p.c6 m x - coeff p.c6 (physicalD p)*(x^2/m)| ≤ C := by
  obtain ⟨A,hA⟩ := critLowerCubic p hk
  obtain ⟨B,θ,hθ,hθ1,hB⟩ := critUpperSmallCubic p hk
  refine ⟨|A|+|B|+1,θ,by positivity,hθ,hθ1,?_⟩
  filter_upwards [hA,hB] with m ha hb
  intro x hx hxθ
  have hband : x^3 ≤ (m:ℝ)^2 := hxθ.trans (by simpa using mul_le_mul_of_nonneg_right hθ1 (sq_nonneg (m:ℝ)))
  rw [abs_le]
  constructor <;> linarith only [ha x hx hband,hb x hx hxθ,le_abs_self A,le_abs_self B,abs_nonneg A,abs_nonneg B]
#print axioms critUniformSmallCubic
theorem criticalCountSmallCubic (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2)
    : ∃ M θ : ℝ, 0 < M ∧ 0 < θ ∧ θ ≤ 1 ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^3 ≤ θ*(m:ℝ)^2 →
    ∀ (F : Type) [Field F] (U : Type) [Fintype U] [Nontrivial U]
      (A B C D : Fin m → U), SquareTree A B C D →
    let S := p.tensorSizes F A B C D a b ((x/m)^2)
    IsLeast S (sInf S) ∧ 0 < sInf S ∧
      |log (↑(sInf S) : ℝ) - center6 m + (1/2)*log x + rate6 p.c6*x -
         coeff p.c6 (physicalD p)*(x^2/m)| ≤ M := by
  obtain ⟨M,θ,hM,hθ,hθ1,h⟩ := critUniformSmallCubic p hk
  refine ⟨M,θ,hM,hθ,hθ1,?_⟩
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


#print axioms criticalCountSmallCubic
end ArcCost.Endpoint.MD
end
