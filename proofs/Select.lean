import Mesh
import OAI.LinearAlgebra.SpectralBooks.SelectorSubrank
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open Finset
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1600000
variable {I J U F : Type} [Fintype I] [Fintype J] [Fintype U] [Nonempty U] [Field F]
abbrev TC (U F : Type) [Fintype U] [Field F] := TensorClass.{0} U F
abbrev NP (U F : Type) [Fintype U] [Nonempty U] [Field F] := NonzeroProduct.{0} U F
abbrev cl (x : NP U F) := classOfProduct x
lemma clplus (x y : NP U F) : cl (x+y) = cl x * cl y := rfl
lemma cltimes (n : ℕ) (x : NP U F) : cl (n • x) = cl x ^ n := by
  induction n with
  | zero => rw [zero_smul,pow_zero]; rfl
  | succ n ih => rw [succ_nsmul,clplus,ih,pow_succ]
lemma clsum (f : I → NP U F) : cl (∑ i, f i) = ∏ i, cl (f i) := by
  classical
  suffices ∀ s : Finset I, cl (∑ i ∈ s, f i) = ∏ i ∈ s, cl (f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; rfl
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,clplus,ih]
lemma tsum {f g : I → TC U F} (h : ∀ i, f i ≤ g i) : ∑ i, f i ≤ ∑ i, g i := by
  classical
  suffices ∀ s : Finset I, ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi]; exact add_mono (h i) ih
lemma tprod {f g : I → TC U F} (h : ∀ i, f i ≤ g i) : ∏ i, f i ≤ ∏ i, g i := by
  classical
  suffices ∀ s : Finset I, ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi,prod_insert hi]; exact mul_mono (h i) ih
lemma tpow {x y : TC U F} (h : x ≤ y) (n : ℕ) : x^n ≤ y^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ]; exact mul_mono ih h
lemma exponent (x : NP U F) {m n : ℕ} (h : m ≤ n) : cl x ^ m ≤ cl x ^ n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have j : 1 ≤ cl x ^ d := by rw [← cltimes]; exact unit_le_nonzeroClass (d • x).toMul
  simpa only [mul_one] using mul_mono (le_refl (cl x^m)) j
lemma scalar {m n : ℕ} (h : m ≤ n) : (m:TC U F) ≤ n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  simpa using add_mono (le_refl (m:TC U F)) (zero_le_tensor (d:TC U F))

variable (A B C D : I → U)
def Connected : Prop :=
  ∀ f : U → Bool, (∀ i, f (A i)=f (B i) ∧ f (C i)=f (D i) ∧
    f (B i)=f (C i) ∧ f (D i)=f (A i)) → ∀ v w, f v=f w
def sides : PortGraph U (I × Fin 4) where
  tail e := ![A e.1,C e.1,B e.1,D e.1] e.2
  head e := ![B e.1,D e.1,C e.1,A e.1] e.2

theorem selector (F : Type) [Field F] (conn : Connected A B C D) :
    2 ≤ cl (give A B C D (fun (_ : Unit) _ => 1) (fun _ _ => 1) F ()) := by
  let v₀ := Classical.arbitrary U
  have u := (sides A B C D).two_le_rawWiring_of_connected F v₀
    (fun f h v => conn f (fun i => ⟨h (i,0),h (i,1),h (i,2),h (i,3)⟩) v v₀)
  rw [PortGraph.ofRaw_rawWiring,Fintype.prod_prod_type] at u
  rw [show give A B C D (fun (_ : Unit) _ => 1) (fun _ _ => 1) F () =
    ∑ i, ((bit F (A i) (B i)+bit F (C i) (D i)) +
      (bit F (B i) (C i)+bit F (D i) (A i))) by simp [give],clsum]
  apply u.trans_eq
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_four,clplus,clplus,clplus,mul_assoc,mul_assoc,mul_assoc]
  rfl

def supply (F : Type) [Field F] (r s : I → ℕ) : TC U F :=
  cl (give A B C D (fun _ : Unit => r) (fun _ => s) F ())

lemma supply_mono (r s t u : I → ℕ) (hr : ∀ i, r i ≤ t i) (hs : ∀ i, s i ≤ u i) :
    supply A B C D F r s ≤ supply A B C D F t u := by
  simp only [supply,give,clsum,clplus,cltimes]
  exact tprod fun i => mul_mono
    (exponent (bit F (A i) (B i)+bit F (C i) (D i)) (hr i))
    (exponent (bit F (B i) (C i)+bit F (D i) (A i)) (hs i))

lemma supply_add (r s t u : I → ℕ) :
    supply A B C D F r s * supply A B C D F t u =
      supply A B C D F (r+t) (s+u) := by
  unfold supply give
  rw [← clplus,← Finset.sum_add_distrib]
  simp only [Pi.add_apply,add_smul]
  congr 1
  exact sum_congr rfl fun _ _ => by ac_rfl

theorem selectorPaid (conn : Connected A B C D) (t : ℕ) (r s : I → ℕ) :
    (2:TC U F)^t * supply A B C D F r s ≤
      supply A B C D F (fun i => t+r i) (fun i => t+s i) := by
  have b : (2:TC U F) ^ t ≤ supply A B C D F (fun _ => t) (fun _ => t) := by
    apply (tpow (selector A B C D F conn) t).trans_eq
    rw [← cltimes]
    simp [supply,give,Finset.smul_sum,smul_add]
  exact (mul_mono b (le_refl _)).trans_eq (supply_add A B C D _ _ r s)
lemma packProd (r s : J → I → ℕ) (w : J → ℕ) :
    ∏ j, cl (give A B C D r s F j) ^ w j =
    supply A B C D F (fun i => ∑ j, w j * r j i) (fun i => ∑ j, w j * s j i) := by
  simp only [supply,give,clsum,clplus,cltimes,← prod_pow]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  simp only [mul_pow,prod_mul_distrib,← pow_mul,prod_pow_eq_pow_sum]
  simp [Nat.mul_comm]
lemma any_term (Y : J → TC U F) (j : J) : Y j ≤ ∑ k, Y k := by
  classical
  rw [← Finset.sum_erase_add _ _ (mem_univ j)]
  simpa only [zero_add] using add_mono (zero_le_tensor (∑ k ∈ univ.erase j, Y k)) (le_refl (Y j))

#print axioms selectorPaid
#print axioms packProd
end ArcCost
end
