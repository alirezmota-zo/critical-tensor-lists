import TensorCount
open Real Filter Topology
noncomputable section
namespace ArcCost.Resolution.Flower
set_option maxHeartbeats 1200000

abbrev V (I : Type) := Option (I × Fin 3)
variable {I : Type}
def hub (_ : I) : V I := none
def leg (j : Fin 3) (i : I) : V I := some (i,j)
def seen (s : Finset I) : Set (V I) := {x | ∀ i j, x = some (i,j) → i ∈ s}
def shape (I : Type) := @corners I (V I) hub (leg 0) (leg 1) (leg 2)

lemma injective (i : I) : Function.Injective (shape I i) := by
  intro k l
  fin_cases k <;> fin_cases l <;> simp [shape,corners,hub,leg]

lemma build (s : Finset I) : SquareBuild (shape I) (s : Set I) (seen s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : seen (∅ : Finset I) = {none} := by
      ext x
      cases x with
      | none => simp [seen]
      | some x => rcases x with ⟨i,j⟩; simp [seen]
    rw [e,Finset.coe_empty]
    exact .root _
  | @insert i s hi ih =>
    have pin : shape I i 0 ∈ seen s := by simp [seen,shape,corners,hub]
    have hsingle : ∀ l, shape I i l ∈ seen s → l = 0 := by
      intro l
      fin_cases l <;> simp [shape,corners,leg,seen,hi]
    have eq : seen (insert i s) = seen s ∪ Set.range (shape I i) := by
      ext x
      cases x with
      | none => simp [seen]
      | some x =>
        rcases x with ⟨t,j⟩
        have z : some (t,j) ∈ Set.range (shape I i) ↔ t=i := by
          constructor
          · rintro ⟨l,h⟩
            fin_cases l <;> simp [shape,corners,leg,hub] at h <;> exact h.1.symm
          · rintro rfl
            fin_cases j
            · exact ⟨1,rfl⟩
            · exact ⟨2,rfl⟩
            · exact ⟨3,rfl⟩
        rw [Set.mem_union,z]
        simp [seen,or_comm]
    rw [eq,Finset.coe_insert]
    exact .attach ih i hi (injective i) 0 pin hsingle

theorem tree (I : Type) [Fintype I] :
    SquareTree (@hub I) (leg 0) (leg 1) (leg 2) := by
  have h := build (Finset.univ : Finset I)
  have e : seen (Finset.univ : Finset I) = Set.univ := by ext; simp [seen]
  rw [e,Finset.coe_univ] at h
  exact h

#print axioms tree
end ArcCost.Resolution.Flower
end
