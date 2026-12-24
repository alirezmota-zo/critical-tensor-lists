import Articulation

/-! A non-vacuity test. Vertex 2 occupies corner C in the first square
and corner D in the next. The second demand pair includes a zero weight. -/
noncomputable section
/-- If at least one square is present, the two diagonal vertices can be
distinguished by their labels in a cut. -/
theorem ArcCost.SquareTree.nontrivial {I U : Type} [Nonempty I]
    {A B C D : I → U} (h : ArcCost.SquareTree A B C D) : Nontrivial U := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨f,ha,hc,_⟩ := h.cut i false
  refine ⟨⟨A i,C i,?_⟩⟩
  intro e
  rw [e,hc] at ha
  contradiction

#print axioms ArcCost.SquareTree.nontrivial
namespace ArcCost.ArticulationCheck

def A : Fin 2 → Fin 7 := ![0,4]
def B : Fin 2 → Fin 7 := ![1,5]
def C : Fin 2 → Fin 7 := ![2,6]
def D : Fin 2 → Fin 7 := ![3,2]
abbrev q := corners A B C D

theorem twoSquares : SquareTree A B C D := by
  have h₀ := SquareBuild.root (q := q) 1
  have inj (i : Fin 2) : Function.Injective (q i) := by
    fin_cases i <;> unfold Function.Injective <;> decide
  have h₁ := h₀.attach 0 (by simp) (inj 0) 1 rfl (by
    intro l; fin_cases l <;> decide)
  have pin : q 1 3 ∈ ({1} : Set (Fin 7)) ∪ Set.range (q 0) := Or.inr ⟨2,rfl⟩
  have onlyOld (l : Fin 4) (hl : q 1 l ∈ ({1} : Set (Fin 7)) ∪ Set.range (q 0)) :
      l = 3 := by
    rcases hl with hl|⟨j,hj⟩
    · change q 1 l = 1 at hl
      revert hl; fin_cases l <;> decide
    · revert hj; fin_cases j <;> fin_cases l <;> decide
  have h₂ := h₁.attach 1 (by simp) (inj 1) 3 pin onlyOld
  have hs : insert 1 (insert 0 (∅ : Set (Fin 2))) = Set.univ := by
    ext i; fin_cases i <;> simp
  have hv : ({1} : Set (Fin 7)) ∪ Set.range (q 0) ∪ Set.range (q 1) = Set.univ := by
    ext u
    refine iff_of_true ?_ (Set.mem_univ _)
    fin_cases u
    · exact Or.inl (Or.inr ⟨0,rfl⟩)
    · exact Or.inl (Or.inr ⟨1,rfl⟩)
    · exact Or.inl (Or.inr ⟨2,rfl⟩)
    · exact Or.inl (Or.inr ⟨3,rfl⟩)
    · exact Or.inr ⟨0,rfl⟩
    · exact Or.inr ⟨1,rfl⟩
    · exact Or.inr ⟨2,rfl⟩
  rw [hs,hv] at h₂
  exact h₂

theorem twoNorms : ∃ p : Fin 7 → ℂ, (∀ u, ‖p u‖ = 1) ∧
    ‖(3:ℝ) • p 0 - (4:ℝ) • p 1‖ = 5 ∧ ‖(3:ℝ) • p 0 + (4:ℝ) • p 1‖ = 5 ∧
    ‖(2:ℝ) • p 4 - (0:ℝ) • p 5‖ = 2 ∧ ‖(2:ℝ) • p 4 + (0:ℝ) • p 5‖ = 2 := by
  obtain ⟨p,hp,ep⟩ := twoSquares.placeReal ![3,2] ![4,0] ![5,2] ![5,2]
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num [On])
  exact ⟨p,hp,(ep 0).2.2.1,(ep 0).2.2.2,(ep 1).2.2.1,(ep 1).2.2.2⟩

#print axioms twoSquares
#print axioms twoNorms

end ArcCost.ArticulationCheck
end
