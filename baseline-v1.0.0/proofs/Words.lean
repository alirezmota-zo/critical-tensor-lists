import Weighted
noncomputable section
open Finset
namespace ArcCost
set_option maxHeartbeats 1300000
variable {I J L : Type} [Fintype J]

theorem fill {a b u v : ℝ} (hu : 0 ≤ u) (_hv : 0 ≤ v)
    (hx : u ≤ a+b) (hy : v ≤ a+b) (h : u^2+v^2 ≤ 2*(a^2+b^2))
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ x y, On a b x y ∧ u ≤ x ∧ v ≤ y := by
  by_cases K : 2*(a^2+b^2) ≤ u^2+(a+b)^2
  · let y := Real.sqrt (2*(a^2+b^2)-u^2)
    have q : y^2 = 2*(a^2+b^2)-u^2 := Real.sq_sqrt (by nlinarith)
    have z : 0 ≤ y := Real.sqrt_nonneg _
    exact ⟨u,y,⟨hu,z,hx,by nlinarith,by linarith⟩,le_rfl,by nlinarith⟩
  · let x := Real.sqrt (2*(a^2+b^2)-(a+b)^2)
    have q : x^2 = 2*(a^2+b^2)-(a+b)^2 := Real.sq_sqrt (by nlinarith)
    have z : 0 ≤ x := Real.sqrt_nonneg _
    exact ⟨x,a+b,⟨z,by positivity,by nlinarith [mul_nonneg ha hb],le_rfl,
      by linarith⟩,by nlinarith,hy⟩

lemma moment (p f : J → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) :
    (∑ j, p j * f j)^2 ≤ ∑ j, p j * (f j)^2 := by
  let z := ∑ j, p j * f j
  have S : ∑ j, (p j * (f j)^2 - 2*z*(p j * f j) + p j*z^2) ≥ 0 := by
    exact Finset.sum_nonneg fun j _ => by
      linarith only [mul_nonneg (hp j) (sq_nonneg (f j-z))]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,hs] at S
  unfold z at S
  linarith only [S]

lemma meanArc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p x y : J → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (H : ∀ j, On a b (x j) (y j)) :
    ∃ X Y, On a b X Y ∧ ∑ j, p j * x j ≤ X ∧ ∑ j, p j * y j ≤ Y := by
  apply fill (sum_nonneg fun j _ => mul_nonneg (hp j) (H j).1)
    (sum_nonneg fun j _ => mul_nonneg (hp j) (H j).2.1) _ _ _ ha hb
  · exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (H j).2.2.1 (hp j)).trans
      (by rw [← sum_mul,hs,one_mul])
  · exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (H j).2.2.2.1 (hp j)).trans
      (by rw [← sum_mul,hs,one_mul])
  · refine (add_le_add (moment p x hp hs) (moment p y hp hs)).trans ?_
    rw [← sum_add_distrib]
    simp only [← mul_add,fun j => (H j).2.2.2.2,← sum_mul,hs,one_mul]
    exact le_rfl

def Cover (a b : I → ℕ) (X Y : L → I → ℝ) : Prop :=
  ∀ x y : I → ℝ, (∀ i, On (a i) (b i) (x i) (y i)) →
    ∃ l, ∀ i, x i ≤ X l i ∧ y i ≤ Y l i

lemma pad {p x : J → ℝ} {r w : J → ℕ} {k n : ℕ} {X : ℝ}
    (hn : 0 < n) (hw : ∑ j, w j = n) (he : ∀ j, p j = (w j : ℝ)/n)
    (h : ∑ j, p j*x j ≤ X) (hr : ∀ j, (r j:ℝ) ≤ k*x j/2+1) :
    ∑ j, (w j : ℝ)*(r j:ℝ) ≤ n*(k*X/2+1) := by
  have N : 0 < (n : ℝ) := by positivity
  have s : ∑ j, (w j:ℝ) = n := by exact_mod_cast hw
  have d : ∑ j, (w j:ℝ)*x j ≤ X*n := by
    simp only [he,div_mul_eq_mul_div,← sum_div] at h
    exact (div_le_iff₀ N).mp h
  calc
    _ ≤ ∑ j, ((k:ℝ)/2*((w j:ℝ)*x j)+(w j:ℝ)) := by
      exact sum_le_sum fun j _ => by
        linarith only [mul_le_mul_of_nonneg_left (hr j) (Nat.cast_nonneg (w j) : (0:ℝ) ≤ w j)]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,s]
      linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem words (a b : I → ℕ) (X Y : L → I → ℝ) (h : Cover a b X Y)
    (k : ℕ) (r s : J → I → ℕ)
    (H : ∀ j i, ∃ x y, On (a i) (b i) x y ∧
      (r j i:ℝ) ≤ k*x/2+1 ∧ (s j i:ℝ) ≤ k*y/2+1)
    {n : ℕ} (hn : 0 < n) (w : J → ℕ) (hw : ∑ j, w j = n) :
    ∃ l, ∀ i, ∑ j, (w j:ℝ)*(r j i:ℝ) ≤ n*(k*X l i/2+1) ∧
      ∑ j, (w j:ℝ)*(s j i:ℝ) ≤ n*(k*Y l i/2+1) := by
  choose x y ha hr hs using H
  let p (j : J) := (w j:ℝ)/n
  have hp (j) : 0 ≤ p j := by unfold p; positivity
  have he : ∑ j, p j = 1 := by
    simp only [p,← sum_div,← Nat.cast_sum,hw,div_self (by positivity : (n:ℝ) ≠ 0)]
  choose u v hu hx hy using fun i => meanArc (Nat.cast_nonneg (a i)) (Nat.cast_nonneg (b i))
    p (fun j => x j i) (fun j => y j i) hp he (fun j => ha j i)
  obtain ⟨l,hl⟩ := h u v hu
  exact ⟨l,fun i => ⟨pad hn hw (fun _ => rfl) ((hx i).trans (hl i).1) (fun j => hr j i),
    pad hn hw (fun _ => rfl) ((hy i).trans (hl i).2) (fun j => hs j i)⟩⟩

#print axioms words
end ArcCost
end
