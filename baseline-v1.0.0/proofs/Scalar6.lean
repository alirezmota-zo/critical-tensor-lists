import Scalar6Square

/-!
A lower scalar certificate for the endpoint of slope two.
No condition on h is needed outside [0,Z] because the tail is clipped.
-/
open Real Filter
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1600000

/-- Explicit global penalty and large-price hypotheses. -/
theorem scalar6_explicit {h : ℝ → ℝ} {c C Z ε γ q : ℝ}
    (hc : 0 < c) (hC : c < C) (hz : 0 < Z)
    (hh : ∀ s ∈ Set.Icc 0 Z, h s ≤ 2*s+c*s^2) (he : 0 < ε)
    (hg : 0 < γ) (eq : 16*γ*C = C-c)
    (hq : 0 < q) (stop : 1 ≤ C*q*Z^2) (big : 128*C^2 ≤ γ*min (8*γ*C) ε*q)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    tail6 C q s - tail6 C q t ≤
      (1/4)*exp (q*(t-h s)+ε/q - γ*min 1 ((q*(t-s)-log 2)^2)) := by
  have cp := hc.trans hC
  by_cases zero : 1-C/q*poly6 (q*s) ≤ 0
  · have z : tail6 C q s = 0 := by rw [tail6,max_eq_left zero,mul_zero]
    rw [z]
    exact le_trans (sub_nonpos.mpr (tail6_nonneg C q t)) (by positivity)
  have pos := lt_of_not_ge zero
  have small : s ≤ Z := by
    by_contra! hZ
    have h1 : tail6 C q s ≤ tail6 C q Z := tail6_anti cp hq hz.le hs hZ.le
    rw [tail6_stop cp hq hz stop,tail6,max_eq_right pos.le] at h1
    exact (not_lt_of_ge h1) (mul_pos (exp_pos _) pos)
  have qs : C*(q*s)^2 ≤ q := by
    have ln : 0 ≤ log 2 := log_nonneg (by norm_num)
    have g : (q*s)^2 ≤ poly6 (q*s) := by
      unfold poly6
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    have lead : C/q*poly6 (q*s) < 1 := by linarith only [pos]
    rw [div_mul_eq_mul_div,div_lt_iff₀ hq,one_mul] at lead
    exact le_trans (mul_le_mul_of_nonneg_left g cp.le) lead.le
  let T := q*(t-s)
  have ht : 0 ≤ T := mul_nonneg hq.le (sub_nonneg.mpr hst)
  have et : exp (-q*t) = exp (-q*s)*exp (-T) := by
    rw [← exp_add]
    congr 1
    unfold T
    ring
  have id : 1/4*exp (T-q*s)*(4*exp (-T)) = exp (-q*s) := by
    rw [show 1/4*exp (T-q*s)*(4*exp (-T)) = exp (T-q*s)*exp (-T) by ring,← exp_add]
    congr 1
    ring
  calc
    _ ≤ exp (-q*s)*((1-C/q*poly6 (q*s)) - exp (-T)*(1-C/q*poly6 (q*s+T))) := by
      rw [tail6,max_eq_right pos.le,tail6,et,show q*s+T = q*t by unfold T; ring,
        mul_sub (exp (-q*s)) (1-C/q*poly6 (q*s)),← mul_assoc (exp (-q*s)) (exp (-T))]
      apply sub_le_sub_left
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    _ = 1/4*exp (T-q*s)*(4*exp (-T)*
        ((1-C/q*poly6 (q*s)) - exp (-T)*(1-C/q*poly6 (q*s+T)))) := by
      rw [← mul_assoc,id]
    _ ≤ 1/4*exp (T-q*s)*exp ((ε-c*(q*s)^2)/q - γ*min 1 ((T-log 2)^2)) :=
      mul_le_mul_of_nonneg_left
        (rawGap6 hc hC hg eq he hq qs (mul_nonneg hq.le hs) ht big) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc,← exp_add]
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
      unfold T
      field_simp
      linarith only [mul_le_mul_of_nonneg_left (hh s ⟨hs,small⟩) (sq_nonneg q)]

/-- A single positive penalty works simultaneously for all location and width
pairs at all sufficiently large prices. -/
theorem scalar6 {h : ℝ → ℝ} {c C Z ε : ℝ}
    (hc : 0 < c) (hC : c < C) (hz : 0 < Z)
    (hh : ∀ s ∈ Set.Icc 0 Z, h s ≤ 2*s+c*s^2) (he : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ q in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    tail6 C q s - tail6 C q t ≤
      (1/4)*exp (q*(t-h s)+ε/q - γ*min 1 ((q*(t-s)-log 2)^2)) := by
  have cp := hc.trans hC
  let γ := (C-c)/(16*C)
  have hg : 0 < γ := div_pos (sub_pos.mpr hC) (by positivity)
  have eq : 16*γ*C = C-c := by
    unfold γ
    field_simp
  refine ⟨γ,hg,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1/(C*Z^2)),
    eventually_ge_atTop (128*C^2/(γ*min (8*γ*C) ε))] with q hq a b
  rw [div_le_iff₀ (by positivity)] at a b
  exact scalar6_explicit hc hC hz hh he hg eq hq (by linarith only [a]) (by linarith only [b])

#print axioms scalar6_explicit
#print axioms scalar6
end ArcCost.Endpoint
end
