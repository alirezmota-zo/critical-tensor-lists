import Packet
import Words
open OAI.LinearAlgebra.SpectralBooks SiteTensor
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1500000
variable {I L U : Type} [Fintype I] [Fintype U] [Nonempty U] (a b : I → ℕ) (k : ℕ)

lemma round {x : ℝ} {u : ℕ} (hx : 0 ≤ x) (hu : x ≤ u) :
    ∃ r : Fin (u+1), x ≤ (r.val:ℝ) ∧ (r.val:ℝ) ≤ x+1 :=
  ⟨⟨⌈x⌉₊,Nat.lt_succ_of_le (Nat.ceil_le.mpr hu)⟩,Nat.le_ceil x,(Nat.ceil_lt_add_one hx).le⟩

def cap (i : I) := k*(a i+b i)
abbrev Pair := ∀ i, Fin (cap a b k i+1) × Fin (cap a b k i+1)
def available (p : Pair a b k) : Prop := ∀ i, ∃ x y, On (a i) (b i) x y ∧
    ((p i).1.val:ℝ) ≤ k*x/2+1 ∧ ((p i).2.val:ℝ) ≤ k*y/2+1
abbrev Choices := {p : Pair a b k // available a b k p}
def left (j : Choices a b k) (i : I) := (j.val i).1.val
def right (j : Choices a b k) (i : I) := (j.val i).2.val

omit [Fintype I] in
theorem meshExists : Mesh a b k (left a b k) (right a b k) := by
  intro x y h
  have bnd (i : I) (z : ℝ) (hz : z ≤ (a i:ℝ)+b i) : k*z/2 ≤ (cap a b k i:ℝ) := by
    simp only [cap,Nat.cast_mul,Nat.cast_add]
    linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k : (0:ℝ) ≤ k),
      show (0:ℝ) ≤ k*((a i:ℝ)+b i) by positivity]
  choose r hr er using fun i => round (by have := (h i).1; positivity) (bnd i _ (h i).2.2.1)
  choose s hs es using fun i => round (by have := (h i).2.1; positivity) (bnd i _ (h i).2.2.2.1)
  exact ⟨⟨fun i => (r i,s i),fun i => ⟨x i,y i,h i,er i,es i⟩⟩,fun i => ⟨hr i,hs i⟩⟩

omit [Fintype I] in
theorem inhabitedChoices : Nonempty (Choices a b k) := by
  have H (i) : On (a i) (b i) ((a i:ℝ)+b i) |(a i:ℝ)-b i| := by
    refine ⟨by positivity,by positivity,le_rfl,abs_le.mpr ⟨?_,?_⟩,?_⟩
    · linarith [Nat.cast_nonneg (a i) (α:=ℝ)]
    · linarith [Nat.cast_nonneg (b i) (α:=ℝ)]
    · rw [sq_abs]; ring
  obtain ⟨j,_⟩ := meshExists a b k _ _ H
  exact ⟨j⟩

open scoped Classical in
theorem coveredPacket (A B C D : I → U) (F : Type) [Field F]
    (X Y : L → I → ℝ) (cov : Cover a b X Y) {η : ℝ} (he : 0 < η) (N : ℕ) :
    ∃ n t : ℕ, N < n ∧ (t : ℝ) ≤ η*n ∧
      ∀ R : Raw.{0} U F, ofRaw R = classOfProduct (want A B C D a b k F) ^ n →
      ∃ H : ℕ, H ≤ 2^t ∧ ∃ z : Fin H → (∀ i, R.Leg i) → F,
      R.coeff = ∑ l, z l ∧ ∀ l, ∃ w : Choices a b k → ℕ, ∑ j, w j = n ∧
      ofRaw { R with coeff := z l } ≤
        ∏ j, classOfProduct (give A B C D (left a b k) (right a b k) F j) ^ w j ∧
      ∃ v, ∀ i, ∑ j, (w j:ℝ)*(left a b k j i:ℝ) ≤ n*(k*X v i/2+1) ∧
        ∑ j, (w j:ℝ)*(right a b k j i:ℝ) ≤ n*(k*Y v i/2+1) := by
  let _ := inhabitedChoices a b k
  obtain ⟨n,t,hn,ht,h⟩ := packet A B C D a b k _ _ F (meshExists a b k) he N
  refine ⟨n,t,hn,ht,fun R hR => ?_⟩
  obtain ⟨H,hH,z,hz,g⟩ := h R hR
  refine ⟨H,hH,z,hz,fun l => ?_⟩
  obtain ⟨w,hw,e⟩ := g l
  exact ⟨w,hw,e,words a b X Y cov k (left a b k) (right a b k)
      (fun j => j.property) (Nat.zero_le N |>.trans_lt hn) w hw⟩
#print axioms coveredPacket
end ArcCost
end
