import OAI.Geometry.HyperbolicGroups.CATZero

noncomputable section
open OAI.HyperbolicObstruction
namespace ArcCost
set_option maxHeartbeats 1800000
variable {X : Type*} [MetricSpace X]

theorem cross (h : CATZero X) (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist b c ^ 2 + dist d a ^ 2 +
      2 * dist a b * dist c d := by
  rcases eq_or_ne a b with rfl|hab
  · simp [dist_comm d a]
  rcases eq_or_ne c d with rfl|hcd
  · simp [dist_comm c a,add_comm]
  have A := dist_pos.mpr hab
  have C := dist_pos.mpr hcd
  have P := add_pos A C
  let t := dist a b / (dist a b + dist c d)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg A.le P.le,
    (div_le_iff₀ P).mpr (by linarith)⟩
  have hb := CATZero.segment_cn h a c b ht
  have hd := CATZero.segment_cn h a c d ht
  have hm := CATZero.segment_cn h b d (CATZero.segment h a c t) ht
  rw [dist_comm b (CATZero.segment h a c t), dist_comm b a] at hb
  rw [dist_comm d (CATZero.segment h a c t), dist_comm d c] at hd
  have K : 0 ≤ (1-t)^2 * dist a b ^2 + t^2 * dist c d ^2 +
      t*(1-t)*(dist b c ^2 + dist d a ^2 - (dist a c ^2 + dist b d ^2)) := by
    linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hd ht.1, hm,
      sq_nonneg (dist (CATZero.segment h a c t) (CATZero.segment h b d t))]
  dsimp [t] at K
  field_simp at K
  apply le_of_mul_le_mul_left _ (mul_pos A C)
  linarith only [K]

theorem disk (h : CATZero X) (a b c d : X) :
    dist a c ^2 + dist b d ^2 ≤
    2 * (((dist a b + dist c d)/2)^2 + ((dist b c + dist d a)/2)^2) := by
  have H := cross h b c d a
  rw [dist_comm c a] at H
  linarith only [H, cross h a b c d]

theorem arcsupport {p q u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (d : p^2+q^2 ≤ 2*(u^2+v^2)) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x^2+y^2 = 4 ∧ p+q ≤ x*u+y*v := by
  by_cases H : u^2+v^2 = 0
  · refine ⟨2,0,by norm_num,le_rfl,by norm_num,?_⟩
    nlinarith [sq_nonneg (p-q)]
  let r := Real.sqrt (u^2+v^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm H))
  have rr : r^2 = u^2+v^2 := Real.sq_sqrt (by positivity)
  refine ⟨2*u/r,2*v/r,by positivity,by positivity,?_,?_⟩
  · field_simp
    linarith only [rr]
  · have U : p+q ≤ 2*r := by nlinarith [sq_nonneg (p-q)]
    field_simp
    nlinarith only [rr,mul_le_mul_of_nonneg_right U hr.le]

theorem support (h : CATZero X) (a b c d : X) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x^2+y^2 = 4 ∧
    dist a c + dist b d ≤ x*((dist a b+dist c d)/2)+y*((dist b c+dist d a)/2) :=
  arcsupport (by positivity) (by positivity) (disk h a b c d)

#print axioms cross
#print axioms disk
#print axioms support
end ArcCost
end
