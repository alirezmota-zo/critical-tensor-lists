import Upper
open OAI.LinearAlgebra.SpectralBooks SiteTensor Finset Filter
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1900000
open scoped Classical
variable {U F I L : Type} [Fintype U] [Nontrivial U] [Field F] [Fintype I] [Fintype L]

def charge (p q : I → ℝ) (r s : I → ℕ) :=
  ∑ i, (2*p i*r i+2*q i*s i)
def priceBox (p q x y : I → ℝ) := ∑ i, (p i*x i+q i*y i)
def mass (p q : I → ℝ) := ∑ i, (p i+q i)

lemma paidOne {x p : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (c s n k : ℕ) :
    2*p*((c+s*n+reserve (s*n) k x : ℕ) : ℝ) ≤
      ((k:ℝ)*(s*n))*(p*x)+2*((c:ℝ)+2*s*n)*p := by
  have h : (reserve (s*n) k x : ℝ) ≤ ((s*n:ℕ):ℝ)*((k:ℝ)*x/2+1) :=
    Nat.floor_le (by positivity)
  push_cast at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h hp]

lemma paidBox {p q x y : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (c s n k : ℕ) :
    charge p q (fun i => c+s*n+reserve (s*n) k (x i))
      (fun i => c+s*n+reserve (s*n) k (y i)) ≤
    ((k:ℝ)*(s*n))*priceBox p q x y+2*((c:ℝ)+2*s*n)*mass p q := by
  unfold charge priceBox mass
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    linarith only [paidOne (hp i) (hx i) c s n k,paidOne (hq i) (hy i) c s n k]

lemma fit {B V ε : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V) (he : 0 < ε)
    {k s : ℕ} (hk : 8*V < ε*k) (hs : 0 < s) (c : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ n : ℕ, 0 < n ∧ m ≤ k*(s*n) ∧
    ((k:ℝ)*(s*n))*B+2*((c:ℝ)+2*s*n)*V ≤ m*(B+ε) := by
  have pk : 0 < k := by by_contra! g; simp [Nat.eq_zero_of_le_zero g] at hk; linarith
  let d := k*s
  have hd : 0 < d := Nat.mul_pos pk hs
  let H := (d:ℝ)*(B+ε/2)+2*c*V
  obtain ⟨M,hM⟩ := exists_nat_gt (2*H/ε)
  filter_upwards [eventually_ge_atTop M] with m hm
  let n := m/d + 1
  have e1 : m ≤ d*n := by
    have h : m/d < n := Nat.lt_succ_self _
    exact ((Nat.div_lt_iff_lt_mul hd).mp h).le.trans_eq (mul_comm _ _)
  have e2 : d*n ≤ m+d := by
    rw [show n=m/d+1 by rfl,mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le m d) _
  refine ⟨n,Nat.succ_pos _,by rw [← Nat.mul_assoc]; exact e1,?_⟩
  have ec : ((d:ℝ)*n) ≤ (m:ℝ)+d := by exact_mod_cast e2
  have g : 2*H ≤ (m:ℝ)*ε :=
    (div_le_iff₀ he).mp (hM.le.trans (by exact_mod_cast hm))
  have z := mul_le_mul_of_nonneg_right ec (show 0 ≤ B+ε/2 by positivity)
  have w := mul_le_mul_of_nonneg_right hk.le (show 0 ≤ (s:ℝ)*n by positivity)
  dsimp [H,d] at z g
  push_cast at z g
  linarith only [g,z,w]

theorem asymptoticSupply (A B C D : I → U) (a b : I → ℕ) (F : Type) [Field F]
    (conn : Connected A B C D) (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (X Y : L → I → ℝ) (cov : Cover a b X Y) (hx : ∀ l i, 0 ≤ X l i)
    (hy : ∀ l i, 0 ≤ Y l i) {M : ℝ} (hM : 0 ≤ M) (cost : ∀ l, priceBox p q (X l) (Y l) ≤ M)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ r s : L → I → ℕ,
    (∀ l, charge p q (r l) (s l) ≤ m*(M+ε)) ∧
    ∀ T : Raw.{0} U F, ofRaw T = cl (want A B C D a b 1 F) ^ m →
      ∃ Z : L → (∀ v, T.Leg v) → F, T.coeff = ∑ l, Z l ∧
        ∀ l, ofRaw { T with coeff := Z l } ≤ supply A B C D F (r l) (s l) := by
  have hV : 0 ≤ mass p q := sum_nonneg fun i _ => add_nonneg (hp i) (hq i)
  obtain ⟨k,hk⟩ := exists_nat_gt (8*mass p q / ε)
  let s := 1+Fintype.card (Choices a b k)
  have hs : 0 < s := by unfold s; omega
  obtain ⟨c,hc⟩ := restrictions A B C D a b X Y F conn cov k s hs
  have hk' : 8*mass p q < ε*k := by rw [mul_comm ε]; exact (div_lt_iff₀ he).mp hk
  filter_upwards [fit hM hV he hk' hs c] with m hm
  obtain ⟨n,hn,e,j⟩ := hm
  refine ⟨fun l i => c+s*n+reserve (s*n) k (X l i),
    fun l i => c+s*n+reserve (s*n) k (Y l i),fun l => ?_, hc n hn m e⟩
  apply (paidBox hp hq (hx l) (hy l) c s n k).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left (cost l) (by positivity :
    (0:ℝ) ≤ (k:ℝ)*(s*n))) (le_refl _)).trans j

#print axioms asymptoticSupply
end ArcCost
end
