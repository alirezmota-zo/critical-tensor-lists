import Weighted
noncomputable section
open Finset
namespace ArcCost
set_option maxHeartbeats 1200000
theorem directions {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (h : On a b x y) :
    ∃ c d : ℝ, c^2+d^2=1 ∧ (a+b*c)^2+(b*d)^2=x^2 ∧
      (a-b*c)^2+(b*d)^2=y^2 := by
  obtain ⟨hx,hy,h1,h2,h3⟩ := h
  let c := (x^2-a^2-b^2)/(2*a*b)
  have f : 2*a*b*c=x^2-a^2-b^2 := by unfold c; field_simp
  have u : c ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*a*b)
    nlinarith [pow_le_pow_left₀ hx h1 2]
  have v : -1 ≤ c := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*a*b)
    nlinarith [pow_le_pow_left₀ hy h2 2]
  let d := Real.sqrt (1-c^2)
  have e : d^2 = 1-c^2 := Real.sq_sqrt (by nlinarith)
  exact ⟨c,d,by linarith only [e],by linarith only [f,congrArg (fun z : ℝ => b^2*z) e],
    by linarith only [f,h3,congrArg (fun z : ℝ => b^2*z) e]⟩

lemma satellite {d z t : ℝ} (h : d^2 = 1+t^2-2*t*z) :
    d ≤ 1+t^2/2-t*z := by linarith only [h,sq_nonneg (d-1)]

theorem gap {I : Type} [Fintype I] (w z d : I → ℝ) {W x r t : ℝ}
    (hW : 0 < W) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 2*W) (h2 : ∑ i, w i*z i = 2*x)
    (ht : W*t=x-r) (hd : ∀ i, (d i)^2=1+t^2-2*t*z i) :
    ∑ i, w i*d i + 2*t*r ≤ 2*W - (x-r)^2/W := by
  have u : ∑ i, w i*d i ≤ ∑ i, (w i*(1+t^2/2) - t*(w i*z i)) := by
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (satellite (hd i)) (hw i)]
  rw [sum_sub_distrib,← sum_mul,← mul_sum,h1,h2] at u
  have H : (x-r)^2/W = t*(x-r) := by
    rw [div_eq_iff hW.ne']
    linarith only [congrArg (fun z : ℝ => z*(x-r)) ht]
  rw [H]
  linarith only [u,congrArg (fun z : ℝ => z*t) ht]

theorem inflate {I L : Type} (x y : I → ℝ) (X Y : L → I → ℝ)
    {W η ε : ℝ} (hW : 0 < W) (he : 0 ≤ ε) (h : W*η ≤ ε^2)
    {v : ℝ} (lo : 2*W-η ≤ v)
    (hi : ∀ τ : L → ℝ, (∀ l, (∃ i, τ l = x i-X l i ∧ 0 < τ l) ∨
       (∃ i, τ l = y i-Y l i ∧ 0 < τ l)) →
       ∃ l, v ≤ 2*W-(τ l)^2/W) :
    ∃ l, ∀ i, x i ≤ X l i+ε ∧ y i ≤ Y l i+ε := by
  classical
  by_contra! bad
  have f (l : L) : ∃ t : ℝ, ε < t ∧
      ((∃ i, t=x i-X l i ∧ 0 < t) ∨ (∃ i, t=y i-Y l i ∧ 0 < t)) := by
    obtain ⟨i,g⟩ := bad l
    by_cases e : x i ≤ X l i+ε
    · exact ⟨y i-Y l i,by linarith [g e],Or.inr ⟨i,rfl,by linarith [g e]⟩⟩
    · exact ⟨x i-X l i,by linarith,Or.inl ⟨i,rfl,by linarith⟩⟩
  choose τ hh hd using f
  obtain ⟨l,hv⟩ := hi τ hd
  have u : (τ l)^2/W ≤ η := by linarith
  nlinarith only [(div_le_iff₀ hW).mp u,h,hh l,he]

#print axioms directions
#print axioms gap
#print axioms inflate
end ArcCost
end
