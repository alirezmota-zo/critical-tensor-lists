import PhysDefs
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.PhysScalar
set_option maxHeartbeats 1800000

def gam : ℝ := 1/100000

lemma tangent_gap (e : ℝ) :
    |e| ≤ |exp (-e) - 1| * (1 + |e|) := by
  have h1 := Real.add_one_le_exp (-e)
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp e) (exp_pos (-e)).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h2
  have h3 := le_abs_self (exp (-e)-1)
  have h4 := neg_le_abs (exp (-e)-1)
  have h5 := abs_nonneg (exp (-e)-1)
  rcases le_total 0 e with h|h
  · rw [abs_of_nonneg h]
    nlinarith [mul_le_mul_of_nonneg_right h4 h]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonneg h5 (neg_nonneg.mpr h)]

lemma tangent_sq (e : ℝ) :
    e^2 - 2*|e|^3 ≤ (exp (-e) - 1)^2 := by
  set r := exp (-e) - 1
  have he := abs_nonneg e
  have hr := abs_nonneg r
  rw [← sq_abs e, ← sq_abs r]
  rcases le_total |e| |r| with h|h
  · nlinarith [pow_nonneg he 3]
  · have h1 : |e|-|r| ≤ |e|^2 := by
      have h0 : |e| ≤ |r| * (1 + |e|) := tangent_gap e
      nlinarith
    have h2 := mul_le_mul h1 (show |e|+|r| ≤ 2*|e| by linarith)
      (by positivity) (sq_nonneg |e|)
    nlinarith

lemma gap_small {e w A B t : ℝ} (ht : 0 ≤ t) (hA : |A| ≤ t)
    (he : |e-w| ≤ 3*t) (hz : |e-(w+A)| ≤ t*(|w|+3*t))
    (hB : B ≤ t*(|w|+2*t)^2+t^2*(|w|+2*t)) (hw : |w| ≤ 1/64) :
    2*A*w+A^2+B-(exp (-e)-1)^2 ≤ 500*t^3-gam*min 1 (w^2) := by
  have hw0 := abs_nonneg w
  set b := |w|+3*t
  have hb : 0 ≤ b := by unfold b; positivity
  have he' : |e| ≤ b := by
    have h := abs_add_le (e-w) w
    rw [sub_add_cancel] at h
    unfold b; linarith
  have hsum : |e+(w+A)| ≤ 2*b := by
    have h := abs_add_le e (w+A)
    have ha := abs_add_le w A
    unfold b at *; linarith
  have hdiff : (w+A)^2-e^2 ≤ 2*t*b^2 := by
    have h := mul_le_mul hz hsum (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h
    have hl := neg_le_abs ((e-(w+A))*(e+(w+A)))
    nlinarith only [h, hl]
  have hB' : B ≤ 2*t*b^2 := by
    have hl : |w|+2*t ≤ b := by unfold b; linarith
    have h1 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ |w|+2*t by positivity) hl 2) ht
    have h2 := mul_le_mul_of_nonneg_left hl (sq_nonneg t)
    have h3 := mul_le_mul_of_nonneg_right (show t ≤ b by unfold b; linarith)
      (show 0 ≤ t*b by positivity)
    nlinarith only [hB, h1, h2, h3]
  have hC : 2*|e|^3+4*t*b^2 ≤ 4*b^3 := by
    have h := mul_le_mul_of_nonneg_right (show 2*t ≤ b by unfold b; linarith) (sq_nonneg b)
    nlinarith only [h, pow_le_pow_left₀ (abs_nonneg e) he' 3]
  have hD : 4*b^3 ≤ (1/4)*w^2+500*t^3 := by
    have h := mul_nonneg hb (sq_nonneg (|w|-3*t))
    unfold b at h ⊢
    have h' := mul_le_mul_of_nonneg_right hw (sq_nonneg |w|)
    nlinarith only [h, h', pow_nonneg ht 3, sq_abs w]
  have hpen := min_le_right (1:ℝ) (w^2)
  unfold gam
  nlinarith only [hdiff, hB', hC, hD, tangent_sq e, hpen, sq_nonneg w]

lemma displaced {e w A B t : ℝ} (ht : 0 ≤ t) (hs : t ≤ 1/1000000)
    (hA : |A| ≤ t) (he : |e-w| ≤ 3*t) (hz : |e-(w+A)| ≤ t*(|w|+3*t))
    (hB : B ≤ t*(|w|+2*t)^2+t^2*(|w|+2*t)) (hfar : 2*A*w+A^2+B ≤ 2*t) :
    2*A*w+A^2+B-(exp (-e)-1)^2 ≤ 500*t^3-gam*min 1 (w^2) := by
  rcases le_total |w| (1/64) with hw|hw
  · exact gap_small ht hA he hz hB hw
  have h0 : 1/128 ≤ |e| := by
    have h := abs_add_le (w-e) e
    rw [sub_add_cancel, abs_sub_comm w e] at h
    linarith
  have h1 : 1/129 ≤ |exp (-e)-1| := by
    by_contra! hn
    have h := mul_lt_mul_of_pos_right hn (show 0 < 1+|e| by positivity)
    linarith [tangent_gap e]
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/129) h1 2
  rw [sq_abs] at h2
  unfold gam
  linarith only [h2, hfar, hs, pow_nonneg ht 3, min_le_left (1:ℝ) (w^2)]

end ArcCost.Endpoint.MD.PhysScalar
end

