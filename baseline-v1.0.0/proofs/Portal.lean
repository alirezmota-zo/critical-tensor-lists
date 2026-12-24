import VectorCut
import Asymptotic
open OAI.LinearAlgebra.SpectralBooks SiteTensor Finset
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1700000
open scoped Classical
variable {U F I E L : Type} [Fintype U] [Nonempty U] [Field F] [Fintype I] [Fintype E] [Fintype L]
def diagonals (A B C D : I → U) : PortGraph U (I × Bool) where
  tail j := if j.2 then B j.1 else A j.1
  head j := if j.2 then D j.1 else C j.1
def demand (a b : I → ℕ) (n : ℕ) (j : I × Bool) : ℕ :=
  2^(n*(if j.2 then b j.1 else a j.1))
def offer (r s : I → ℕ) (j : I × Fin 4) : ℕ :=
  2^(![r j.1,r j.1,s j.1,s j.1] j.2)
def first (w : I × Fin 4 → ℕ) (i : I) := wt w (i,0)+wt w (i,1)
def second (w : I × Fin 4 → ℕ) (i : I) := wt w (i,2)+wt w (i,3)
def pay (p q : I → ℝ) (w : I × Fin 4 → ℕ) := priceBox p q (first w) (second w)
lemma logbits (n : ℕ) : Real.logb 2 ((2^n:ℕ):ℝ) = n := by
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one]
lemma encodeCost (p q : I → ℝ) (r s : I → ℕ) :
    pay p q (offer r s) = charge p q r s := by
  unfold pay priceBox first second wt charge
  refine sum_congr rfl fun i _ => ?_
  simp [offer,Real.logb_pow]
  ring

lemma wireClass (F : Type) [Field F] (v w : U) (n : ℕ) :
    ofRaw ((Raw.diagonal (Fin 2) F (Fin (2^n))).group ![v,w]) = cl (bit F v w)^n := by
  let f : TC (Fin 2) F →* TC U F := groupMulHom ![v,w]
  change f (ofRaw (Raw.diagonal (Fin 2) F (Fin (2^n)))) =
    f (ofRaw (Raw.diagonal (Fin 2) F (Fin 2))) ^n
  rw [ofRaw_diagonal_fin_eq_natCast,ofRaw_diagonal_fin_eq_natCast,Nat.cast_pow,map_pow]
lemma netBits (F : Type) [Field F] (G : PortGraph U E) (k : E → ℕ) :
    ofRaw (net G F (fun e => 2^k e)) = ∏ e, cl (bit F (G.tail e) (G.head e)) ^ k e := by
  unfold net
  rw [PortGraph.ofRaw_rawWiring]
  exact prod_congr rfl fun e _ => wireClass F _ _ _
variable (A B C D : I → U) (a b : I → ℕ)

theorem targetClass (F : Type) [Field F] (n : ℕ) :
    ofRaw (net (diagonals A B C D) F (demand a b n)) = cl (want A B C D a b 1 F)^n := by
  unfold demand
  rw [netBits,Fintype.prod_prod_type]
  simp only [want,one_smul,clsum,clplus,cltimes,← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool,mul_pow,← pow_mul,← pow_mul,mul_comm]
  simp [diagonals,Nat.mul_comm]

theorem supplyClass (F : Type) [Field F] (r s : I → ℕ) :
    ofRaw (net (sides A B C D) F (offer r s)) = supply A B C D F r s := by
  unfold offer
  rw [netBits,Fintype.prod_prod_type]
  simp only [supply,give,clsum,clplus,cltimes,mul_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_four]
  simp [sides,mul_assoc]

def Scheme (F : Type) [Field F] (n : ℕ) (J : Type) [Fintype J]
    (v : J → L) (w : L → I × Fin 4 → ℕ) : Prop :=
  let T := net (diagonals A B C D) F (demand a b n)
  ∃ Z : J → (∀ u,T.Leg u) → F, T.coeff = ∑ j, Z j ∧
    ∀ j, ofRaw { T with coeff := Z j } ≤ ofRaw (net (sides A B C D) F (w (v j)))

open Filter
theorem actualSupply [Nontrivial U] (F : Type) [Field F] (conn : Connected A B C D)
    (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (X Y : L → I → ℝ) (cov : Cover a b X Y) (hx : ∀ l i, 0 ≤ X l i)
    (hy : ∀ l i, 0 ≤ Y l i) {M : ℝ} (hM : 0 ≤ M) (cost : ∀ l, priceBox p q (X l) (Y l) ≤ M)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ w : L → I × Fin 4 → ℕ, (∀ l e, 0 < w l e) ∧
      (∀ l, pay p q (w l) ≤ n*(M+ε)) ∧ Scheme A B C D a b F n L id w := by
  filter_upwards [asymptoticSupply A B C D a b F conn p q hp hq X Y cov hx hy hM cost he]
    with n hn
  obtain ⟨r,s,hr,h⟩ := hn
  obtain ⟨Z,eq,u⟩ := h _ (targetClass A B C D a b F n)
  refine ⟨fun l => offer (r l) (s l),fun l e => by unfold offer; positivity,
    fun l => by rw [encodeCost]; exact hr l,Z,eq,fun j => ?_⟩
  rw [supplyClass]; exact u j
#print axioms actualSupply
end ArcCost
end
