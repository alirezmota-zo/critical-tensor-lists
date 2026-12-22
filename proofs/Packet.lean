import Weighted
import OAI.LinearAlgebra.SpectralBooks.WireTile
import OAI.LinearAlgebra.SpectralBooks.StrassenRank
import OAI.LinearAlgebra.SpectralBooks.EveryField
import OAI.LinearAlgebra.SpectralBooks.Theorem
import OAI.LinearAlgebra.SpectralBooks.SpectralBookTheorem
import OAI.LinearAlgebra.SpectralBooks.PlacementPullback
import OAI.LinearAlgebra.SpectralBooks.FinitePriceSpace
import OAI.LinearAlgebra.SpectralBooks.GroundFieldComparison
import OAI.LinearAlgebra.SpectralBooks.BookComparison
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped NNReal
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1800000
abbrev Spec (F : Type) [Field F] (U : Type) [Fintype U] [Nonempty U] :=
  ↥(normalizedSpectrum ((· ≤ ·) : TensorClass.{0} U F → _ → Prop))

theorem realize {F U : Type} [Field F] [Fintype U] [Nonempty U] (φ : Spec F U) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CATZero X) (x : U → X),
      ∀ i j, dist (x i) (x j) = rawWireDistance φ 1 i j := by
  obtain ⟨X, _, P, f, _, hf, _⟩ := exists_metric_price_realization φ 1 zero_le_one
  obtain ⟨Y, _, Q, ⟨e⟩, _, hc⟩ := P.exists_complete_catZero_extension
  exact ⟨Y,inferInstance,hc,e.map ∘ f,fun i j => (e.isometry.dist_eq _ _).trans (hf i j)⟩

variable {F : Type} [Field F] {U : Type} [Fintype U] [Nonempty U]
def bit (F : Type) [Field F] (a b : U) : NonzeroProduct.{0} U F :=
  Additive.ofMul ⟨ofRaw ((Raw.diagonal (Fin 2) F (Fin 2)).group ![a,b]),by
    change ofRaw _ ≠ 0
    apply mt (ofRaw_eq_zero_iff _).mp
    apply (Raw.group_ne_zero_iff _ _).mpr
    intro he
    have hh := congrFun he (fun _ => (0 : Fin 2))
    have aux (v : Fin 2) : (fun _ : Fin 2 => (0:Fin 2)) = (fun _ => v) ↔ 0 = v :=
      ⟨fun e => congrFun e 0,by rintro rfl; rfl⟩
    change (Raw.diagonal (Fin 2) F (Fin 2)).coeff (fun _ => (0:Fin 2)) = (0 : F) at hh
    simp [Raw.diagonal,aux] at hh⟩

lemma bitPrice (φ : Spec F U) (a b : U) : logPoint φ (bit F a b) = rawWireDistance φ 1 a b := by
  unfold rawWireDistance rawLogPrice
  rw [one_mul]; rfl


variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
  (A B C D : I → U) (a b : I → ℕ) (k : ℕ) (r s : J → I → ℕ)
def want (K : Type) [Field K] : NonzeroProduct.{0} U K :=
  k • ∑ i, (a i • bit K (A i) (C i) + b i • bit K (B i) (D i))
def give (K : Type) [Field K] (j : J) : NonzeroProduct.{0} U K :=
  ∑ i, (r j i • (bit K (A i) (B i) + bit K (C i) (D i)) +
        s j i • (bit K (B i) (C i) + bit K (D i) (A i)))
def Mesh : Prop :=
  ∀ x y : I → ℝ, (∀ i, On (a i) (b i) (x i) (y i)) →
    ∃ j, ∀ i, (k:ℝ)*x i / 2 ≤ r j i ∧ (k:ℝ)*y i / 2 ≤ s j i

omit [Fintype J] [Nonempty J] in
theorem price (h : Mesh a b k r s) (φ : Spec F U) :
    ∃ j, logPoint φ (want A B C D a b k F) ≤ logPoint φ (give A B C D r s F j) := by
  obtain ⟨X,_,H,p,hp⟩ := realize φ
  choose x y hx hy using fun i => weighted H (p (A i)) (p (B i)) (p (C i)) (p (D i))
    (Nat.cast_nonneg (a i)) (Nat.cast_nonneg (b i))
  obtain ⟨j,hj⟩ := h x y hx
  refine ⟨j,?_⟩
  simp only [want,give,map_sum,map_nsmul,map_add,nsmul_eq_mul,bitPrice,← hp,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (hy i) (Nat.cast_nonneg k : (0:ℝ) ≤ k),
    mul_le_mul_of_nonneg_right (hj i).1
      (show 0 ≤ dist (p (A i)) (p (B i)) + dist (p (C i)) (p (D i)) by positivity),
    mul_le_mul_of_nonneg_right (hj i).2
      (show 0 ≤ dist (p (B i)) (p (C i)) + dist (p (D i)) (p (A i)) by positivity)]

theorem val_le (φ : Spec F U) {X Y : NonzeroProduct.{0} U F}
    (h : logPoint φ X ≤ logPoint φ Y) :
    φ.val (classOfProduct X) ≤ φ.val (classOfProduct Y) := by
  by_contra! e
  apply h.not_gt
  apply Real.logb_lt_logb (by norm_num)
  · exact_mod_cast zero_lt_one.trans_le (one_le_spectral_value φ (unit_le_nonzeroClass Y.toMul))
  exact_mod_cast e

theorem packet (F : Type) [Field F] (h : Mesh a b k r s) {η : ℝ} (he : 0 < η) (N : ℕ) :
    ∃ n t : ℕ, N < n ∧ (t : ℝ) ≤ η*n ∧
      ∀ R : Raw.{0} U F, ofRaw R = classOfProduct (want A B C D a b k F) ^ n →
      ∃ L : ℕ, L ≤ 2^t ∧ ∃ z : Fin L → (∀ i, R.Leg i) → F,
      R.coeff = ∑ l, z l ∧ ∀ l, ∃ w : J → ℕ, ∑ j, w j = n ∧
      ofRaw { R with coeff := z l } ≤
        ∏ j, classOfProduct (give A B C D r s F j) ^ w j := by
  apply exists_finite_packet (classOfProduct (want A B C D a b k F))
    (fun j => classOfProduct (give A B C D r s F j)) (want A B C D a b k F).toMul.property
      (fun j => (give A B C D r s F j).toMul.property) _ he N
  intro φ
  obtain ⟨j,hj⟩ := price A B C D a b k r s h φ
  exact ⟨j,val_le φ hj⟩

#print axioms packet
end ArcCost
end
