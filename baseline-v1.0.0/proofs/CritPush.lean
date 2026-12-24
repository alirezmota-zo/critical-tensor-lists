import CritAnti

/-! One common ambient alphabet for the entire composition count.
Each quota can use only the ambient words of that same total. -/

open Real Finset
noncomputable section
namespace ArcCost.Endpoint.MD

lemma critPush {m : ℕ} (c D J x : ℝ) (F : (Fin m → Fin (m+2)) → ℝ)
    (hF : ∀ f, 0 ≤ F f)
    (h1 : ∀ K : ℕ, ∀ hK : K < m+2, ∀ f ∈ tight m K c D J x,
      1 ≤ F (fun i => Fin.castLE (show K+1 ≤ m+2 from hK) (f i))) :
    tightCount m c D J x ≤ ∑ f, F f := by
  let T (f : Fin m → Fin (m+2)) := ∑ i, (f i).val
  let H (K : ℕ) (f : Fin m → Fin (m+2)) := if T f = K then F f else 0
  have hH (K : ℕ) (f : Fin m → Fin (m+2)) : 0 ≤ H K f := by
    unfold H
    split
    · exact hF f
    · exact le_rfl
  calc
    _ ≤ ∑ K ∈ range (m+2), ∑ f, H K f := by
      apply sum_le_sum
      intro K hKr
      have hK := mem_range.mp hKr
      let e (f : Fin m → Fin (K+1)) (i : Fin m) :=
        Fin.castLE (show K+1 ≤ m+2 from hK) (f i)
      have hi : Set.InjOn e ↑(tight m K c D J x) := by
        intro f _ g _ h
        exact funext fun i => Fin.ext (congrArg (@Fin.val (m+2)) (congrFun h i))
      calc
        _ = ∑ _f ∈ tight m K c D J x, (1 : ℝ) := by simp
        _ ≤ ∑ f ∈ tight m K c D J x, H K (e f) := by
          apply sum_le_sum
          intro f hf
          have ht : T (e f) = K := (mem_filter.mp (mem_filter.mp hf).1).2
          unfold H
          rw [ite_eq_left ht]
          exact h1 K hK f hf
        _ = ∑ f ∈ (tight m K c D J x).image e, H K f := (sum_image hi).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => hH K f)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro f _
      unfold H
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · exact hF f

#print axioms critPush
end ArcCost.Endpoint.MD
end
