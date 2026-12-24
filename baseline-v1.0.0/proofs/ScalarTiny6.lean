import Scalar6

/-! Auxiliary control of very short and very long widths by a single integrable
profile on logarithmic scales. Both constants and thresholds are explicit. -/
open Real Filter
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1400000

def ridge6 (y : ℝ) := min y (1/y)

lemma ridge6_nonneg {y : ℝ} (h : 0 ≤ y) : 0 ≤ ridge6 y :=
  le_min h (div_nonneg zero_le_one h)

theorem ridgeClip6 {S T w : ℝ} (hs : 0 ≤ S) (ht : 0 ≤ T)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hsw : w*S^2 ≤ 1) :
    (1-w*poly6 S) - exp (-T)*max 0 (1-w*poly6 (S+T)) ≤ 6*ridge6 T*exp T := by
  have lu : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have au : 1-w*poly6 S ≤ 1 := sub_le_self _ (by unfold poly6; positivity)
  rcases le_total T 1 with small|large
  · have r : ridge6 T = T := by
      apply min_eq_left
      rcases ht.eq_or_lt with z|p
      · simp [← z]
      · exact small.trans ((le_div_iff₀ p).mpr (by simpa))
    have d : w*(2*S+2*log 2+T) ≤ 5 := by
      linarith only [hsw,hw',mul_nonneg hw (sq_nonneg (S-1)),
        mul_le_mul_of_nonneg_left hu hw,mul_le_mul_of_nonneg_left small hw]
    have inc : (1-w*poly6 S) - max 0 (1-w*poly6 (S+T)) ≤ 5*T := by
      apply le_trans (sub_le_sub_left (le_max_right _ _) _)
      unfold poly6
      linarith only [mul_le_mul_of_nonneg_right d ht]
    have en := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    have first : (1-exp (-T))*(1-w*poly6 S) ≤ T := by
      apply le_trans (mul_le_mul_of_nonneg_left au (sub_nonneg.mpr en))
      linarith only [add_one_le_exp (-T)]
    have second := mul_le_mul_of_nonneg_left inc (exp_pos (-T)).le
    have third := mul_le_mul_of_nonneg_right en ht
    rw [r]
    linarith only [first,second,third,mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr ht) ht]
  · have hp : 0 < T := zero_lt_one.trans_le large
    have r : ridge6 T = 1/T := by
      apply min_eq_right
      exact ((div_le_iff₀ hp).mpr (by simpa using large) : 1/T ≤ 1).trans large
    have cap : 0 ≤ exp (-T)*max 0 (1-w*poly6 (S+T)) :=
      mul_nonneg (exp_pos _).le (le_max_left _ _)
    apply le_trans ((sub_le_self _ cap).trans au)
    rw [r,show 6*(1/T)*exp T = (6*exp T)/T by ring,le_div_iff₀ hp]
    linarith only [ht,add_one_le_exp T]

theorem ridgeExplicit6 {h : ℝ → ℝ} {c C Z q : ℝ}
    (hc : 0 < c) (hC : c < C) (hz : 0 < Z)
    (hh : ∀ s ∈ Set.Icc 0 Z, h s ≤ 2*s+c*s^2)
    (hprice : C ≤ q) (stop : 1 ≤ C*q*Z^2)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    tail6 C q s - tail6 C q t ≤
      (6*exp 1)*ridge6 (q*(t-s))*exp (q*(t-h s)) := by
  have cp := hc.trans hC
  have hq := cp.trans_le hprice
  let T := q*(t-s)
  have ht : 0 ≤ T := mul_nonneg hq.le (sub_nonneg.mpr hst)
  have rp : 0 ≤ ridge6 (q*(t-s)) := ridge6_nonneg ht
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
  have w := div_pos cp hq
  have w' := (div_le_one hq).mpr hprice
  have qs : C/q*(q*s)^2 ≤ 1 := by
    have ln : 0 ≤ log 2 := log_nonneg (by norm_num)
    have g : (q*s)^2 ≤ poly6 (q*s) := by
      unfold poly6
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_left g w.le) (by linarith only [pos])
  have es : exp (-q*s)*exp T ≤ exp 1*exp (q*(t-h s)) := by
    rw [← exp_add,← exp_add,exp_le_exp]
    rw [show C/q*(q*s)^2 = C*q*s^2 by field_simp] at qs
    unfold T
    linarith only [qs,mul_le_mul_of_nonneg_left (hh s ⟨hs,small⟩) hq.le,
      mul_le_mul_of_nonneg_right hC.le (mul_nonneg hq.le (sq_nonneg s))]
  have et : exp (-q*t) = exp (-q*s)*exp (-T) := by
    rw [← exp_add]
    congr 1
    unfold T
    ring
  calc
    _ = exp (-q*s)*((1-C/q*poly6 (q*s)) -
        exp (-T)*max 0 (1-C/q*poly6 (q*s+T))) := by
      rw [tail6,max_eq_right pos.le,tail6,et,show q*s+T = q*t by unfold T; ring]
      ring
    _ ≤ exp (-q*s)*(6*ridge6 T*exp T) :=
      mul_le_mul_of_nonneg_left (ridgeClip6 (mul_nonneg hq.le hs) ht w.le w' qs) (exp_pos _).le
    _ = 6*ridge6 T*(exp (-q*s)*exp T) := by ring
    _ ≤ 6*ridge6 T*(exp 1*exp (q*(t-h s))) :=
      mul_le_mul_of_nonneg_left es (mul_nonneg (by norm_num) rp)
    _ = _ := by unfold T; ring

theorem ridgeBound6 {h : ℝ → ℝ} {c C Z : ℝ}
    (hc : 0 < c) (hC : c < C) (hz : 0 < Z)
    (hh : ∀ s ∈ Set.Icc 0 Z, h s ≤ 2*s+c*s^2) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ q : ℝ in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      tail6 C q s - tail6 C q t ≤ M*ridge6 (q*(t-s))*exp (q*(t-h s)) := by
  have cp := hc.trans hC
  refine ⟨6*exp 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop (1/(C*Z^2))] with q hq a
  rw [div_le_iff₀ (by positivity)] at a
  exact ridgeExplicit6 hc hC hz hh hq (by linarith only [a])

#print axioms ridge6_nonneg
#print axioms ridgeClip6
#print axioms ridgeExplicit6
#print axioms ridgeBound6
end ArcCost.Endpoint
end
