import Portal
open OAI.LinearAlgebra.SpectralBooks SiteTensor Finset
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1500000
open scoped Classical
variable {I U : Type} [Fintype I] (A B C D : I → U) (a b : I → ℕ)
def W := ∑ i, ((a i:ℝ)+b i)

lemma totalDemand (n : ℕ) : wireTotal (demand a b n) = (n:ℝ)*W a b := by
  unfold wireTotal W
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [wt,demand,logbits, Bool.false_eq_true, ↓reduceIte,Nat.cast_mul]
  ring

def Marks (i : I) (j : Bool) (f : U → Bool) : Prop :=
  f (A i) = true ∧ f (C i) = false ∧ f (B i) = j ∧ f (D i) = (!j) ∧
  ∀ k, k ≠ i → f (A k) = f (B k) ∧ f (B k) = f (C k) ∧ f (C k) = f (D k)
def Fits (x y : I → ℝ) (p : U → ℂ) : Prop :=
  (∀ u, ‖p u‖=1) ∧ ∀ i, p (C i) = -p (A i) ∧ p (D i) = -p (B i) ∧
    ‖(a i:ℝ) • p (A i) - (b i:ℝ) • p (B i)‖ = x i ∧
    ‖(a i:ℝ) • p (A i) + (b i:ℝ) • p (B i)‖ = y i

theorem cutSides (w : I × Fin 4 → ℕ) {i : I} {j : Bool} {f : U → Bool}
    (m : Marks A B C D i j f) :
    cutVal (sides A B C D) w f = if j then second w i else first w i := by
  obtain ⟨fa,fc,fb,fd,h⟩ := m
  unfold cutVal
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
  · rw [Fin.sum_univ_four]
    cases j <;> simp [sides,fa,fb,fc,fd,first,second]
  · intro k _ hki
    obtain ⟨u,v,w⟩ := h k hki
    rw [Fin.sum_univ_four]
    simp [sides,u,v,w]
  · simp

theorem cutDrift {p : U → ℂ} {x y : I → ℝ} (P : Fits A B C D a b x y p)
    (n : ℕ) {i : I} {j : Bool} {f : U → Bool} (m : Marks A B C D i j f) :
    ‖drift (diagonals A B C D) p (demand a b n) f‖ =
      2*(n:ℝ)*(if j then y i else x i) := by
  obtain ⟨fa,fc,fb,fd,h⟩ := m
  unfold drift
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
  · obtain ⟨ac,bd,g,k⟩ := P.2 i
    rw [Fintype.sum_bool]
    have u : ∀ z : ℂ, ‖(2*(n:ℝ)) • z‖ = 2*(n:ℝ)*‖z‖ :=
      fun z => by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    cases j
    · rw [ite_eq_right (by decide : ¬false = true),← g,← u]
      congr 1
      simp only [wt,demand,diagonals,logbits, Bool.false_eq_true, ↓reduceIte,Nat.cast_mul,
        orient,fa,fb,fc,fd,ac,bd,Bool.not_false,neg_neg]
      module
    · rw [ite_eq_left rfl,← k,← u]
      congr 1
      simp only [wt,demand,diagonals,logbits,Bool.false_eq_true, ↓reduceIte,Nat.cast_mul,
        orient,fa,fb,fc,fd,ac,bd,Bool.not_true,neg_neg]
      module
  · intro k _ hki
    obtain ⟨u,v,w⟩ := h k hki
    obtain ⟨ac,bd,_⟩ := P.2 k
    rw [Fintype.sum_bool]
    cases z : f (D k) <;> simp [diagonals,ac,bd,orient,u,v,w,z]
  · simp

#print axioms cutDrift
#print axioms cutSides
end ArcCost
end
