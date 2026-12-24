import AllPowers
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open Finset
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1700000
open scoped Classical
variable {U F I L : Type} [Fintype U] [Nontrivial U] [Field F] [Fintype I] [Fintype L]
variable (A B C D : I → U) (a b : I → ℕ) (X Y : L → I → ℝ)
def reserve (m k : ℕ) (x : ℝ) := ⌊(m:ℝ)*(k*x/2+1)⌋₊
def overhead (s n c : ℕ) := c+(1+s)*n

theorem budgetBlock (F : Type) [Field F] (conn : Connected A B C D)
    (cov : Cover a b X Y) (k s : ℕ) (hs : 0 < s) :
    ∃ c : ℕ, ∀ n : ℕ, 0 < n →
    let t := overhead (Fintype.card (Choices a b k)) n c
    cl (want A B C D a b k F) ^ (s*n) ≤
      ∑ l, supply A B C D F
        (fun i => t+reserve (s*n) k (X l i)) (fun i => t+reserve (s*n) k (Y l i)) := by
  let _ := inhabitedChoices a b k
  let x := want A B C D a b k F
  let y := give A B C D (left a b k) (right a b k) F
  have h (f : Spec F U) : ∃ j, f.val (cl x) ≤ f.val (cl (y j)) := by
    obtain ⟨j,hj⟩ := price A B C D a b k _ _ (meshExists a b k) f
    exact ⟨j,val_le f hj⟩
  obtain ⟨c,_,hc⟩ := dominate x y h s
  refine ⟨c,fun n hn => ?_⟩
  let r l i := reserve (s*n) k (X l i)
  let v l i := reserve (s*n) k (Y l i)
  let z (l : L) := supply A B C D F (r l) (v l)
  have g (w : Choices a b k → ℕ) (hw : ∑ j, w j=s*n) :
      ∃ l, ∏ j, cl (y j)^w j ≤ z l := by
    obtain ⟨l,hL⟩ := words a b X Y cov k (left a b k) (right a b k)
      (fun j => j.property) (Nat.mul_pos hs hn) w hw
    refine ⟨l,?_⟩
    unfold y z
    rw [packProd]
    apply supply_mono
    · intro i
      apply Nat.le_floor
      push_cast
      simpa only [Nat.cast_mul] using (hL i).1
    · intro i
      apply Nat.le_floor
      push_cast
      simpa only [Nat.cast_mul] using (hL i).2
  exact (payWords x y z n c s (hc n hn) g).trans
    (tsum fun l => selectorPaid A B C D conn _ (r l) (v l))

theorem restrictions (F : Type) [Field F] (conn : Connected A B C D)
    (cov : Cover a b X Y) (k s : ℕ) (hs : 0 < s) :
    ∃ c : ℕ, ∀ n : ℕ, 0 < n → ∀ m : ℕ, m ≤ k*(s*n) →
    let t := overhead (Fintype.card (Choices a b k)) n c
    ∀ T : Raw.{0} U F, ofRaw T = cl (want A B C D a b 1 F) ^ m →
      ∃ Z : L → (∀ v, T.Leg v) → F, T.coeff = ∑ l, Z l ∧
      ∀ l, ofRaw { T with coeff := Z l } ≤ supply A B C D F
        (fun i => t+reserve (s*n) k (X l i)) (fun i => t+reserve (s*n) k (Y l i)) := by
  obtain ⟨c,h⟩ := budgetBlock A B C D a b X Y F conn cov k s hs
  refine ⟨c,fun n hn m hm T eq => ?_⟩
  apply images_of_le_sum
  rw [eq]
  apply (exponent _ hm).trans
  rw [pow_mul,← cltimes]
  have e : k • want A B C D a b 1 F = want A B C D a b k F := by simp [want]
  rw [e]
  exact h n hn
#print axioms restrictions
end ArcCost
end
