import Mathlib
open Finset
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [Nonempty I]

lemma scale (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) (k : I → ℕ) :
    ∃ (i : I) (w : ℝ), 0 ≤ w ∧ z i=((k i:ℝ)+1)*w ∧
      (∀ j, z j ≤ ((k j:ℝ)+1)*w) := by
  obtain ⟨i,_,h⟩ := (Finset.univ : Finset I).exists_max_image
    (fun j => z j/((k j:ℝ)+1)) Finset.univ_nonempty
  refine ⟨i,z i/((k i:ℝ)+1),div_nonneg (hz i) (by positivity),?_,?_⟩
  · field_simp
  · intro j
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < (k j:ℝ)+1)).mp (h j (mem_univ j))

theorem composition (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) (K : ℕ) :
    ∃ (k : I → ℕ) (w : ℝ), ∑ i, k i = K ∧ 0 ≤ w ∧
      ∀ i, (k i:ℝ)*w ≤ z i ∧ z i ≤ ((k i:ℝ)+1)*w := by
  classical
  induction K with
  | zero =>
    obtain ⟨_,w,h,_,hub⟩ := scale z hz (fun _ => 0)
    exact ⟨fun _ => 0,w,by simp,h,fun j => ⟨by simpa using hz j,hub j⟩⟩
  | succ n ih =>
    obtain ⟨k,v,hk,_,hw⟩ := ih
    obtain ⟨i,u,hu,he,hb⟩ := scale z hz k
    have uv : u ≤ v := le_of_mul_le_mul_left (he.ge.trans (hw i).2) (by positivity)
    let l (j : I) := k j + if j=i then 1 else 0
    obtain ⟨a,w,h,ha,hub⟩ := scale z hz l
    have wu : w ≤ u := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (l a:ℝ)+1)
      rw [← ha]
      have kl : (k a:ℝ) ≤ l a := by exact_mod_cast (Nat.le_add_right (k a) (if a=i then 1 else 0))
      exact (hb a).trans (mul_le_mul_of_nonneg_right (by linarith only [kl]) hu)
    refine ⟨l,w,by simp [l,sum_add_distrib,hk],h,fun j => ⟨?_,hub j⟩⟩
    by_cases hji : j=i
    · subst j
      simp only [l,↓reduceIte,Nat.cast_add,Nat.cast_one]
      exact (mul_le_mul_of_nonneg_left wu (by positivity)).trans he.ge
    · simp only [l,ite_eq_right hji,add_zero]
      exact (mul_le_mul_of_nonneg_left (wu.trans uv) (by positivity)).trans (hw j).1

omit [Nonempty I] in
theorem gridCost (k : I → ℕ) {w r c : ℝ} (hw : 0 ≤ w)
    (h : r*((∑ i, (k i:ℝ))+Fintype.card I) ≤ c*(∑ i, (k i:ℝ))) :
    ∑ i, (r*((k i:ℝ)+1)*w-c*((k i:ℝ)*w)) ≤ 0 := by
  simp only [sum_sub_distrib,← sum_mul,← mul_sum,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul,mul_one]
  linarith only [mul_le_mul_of_nonneg_right h hw]

theorem intervalMass {a b : ℝ} (ha : 0 < a) (hb : Real.exp (a*b)=1+a)
    (w : ℝ) :
    1-Real.exp (-a*w) ≤ a/(1+a)*Real.exp (w-b) := by
  have h : (1+a)*Real.exp (-a*w) = Real.exp (-a*(w-b)) := by
    rw [← hb,← Real.exp_add]; congr 1; ring
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 1+a)]
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w-b)) ha.le,
    Real.add_one_le_exp (-a*(w-b)),h]

theorem shell {s t d k U : ℝ} (hk : 0 ≤ k)
    (small : s ≤ U) (cost : t-k*s ≤ d) : t ≤ k*U+d := by
  linarith only [cost,mul_le_mul_of_nonneg_left small hk]
#print axioms composition
#print axioms gridCost
#print axioms intervalMass
end ArcCost
end
