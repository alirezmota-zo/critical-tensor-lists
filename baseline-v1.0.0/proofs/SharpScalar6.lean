import Scalar6

/-!
Uniform scalar certificate with the endpoint coefficient unchanged.
The exponential tangent bound at half the argument leaves a positive quartic
remainder, sufficient for the cubic cost and the squared off-centre error.
-/
open Real Filter
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1800000

/-- Cost of absorbing the cubic and the lower-degree terms by a quartic.
The surplus is a constant independent of the location and price. -/
lemma sharpSurplus6 {c D : ℝ} (hc : 0 < c) (hd : 0 < D) :
    ∃ β : ℝ, 0 < β ∧ ∀ S : ℝ, 0 ≤ S →
      D*S^3+4096*c^2*(S+1)^2 ≤ c^2*S^4/8+β/4 := by
  let R := max 1 (8*(D+16384*c^2)/c^2)
  have hr : 1 ≤ R := le_max_left _ _
  have hr' : 0 < R := zero_lt_one.trans_le hr
  let β := 4*(D*R^3+4096*c^2*(R+1)^2)
  have hp : 0 < β := by unfold β; positivity
  refine ⟨β,hp,?_⟩
  intro S hs
  rcases le_total S R with small | large
  · have g : D*S^3+4096*c^2*(S+1)^2 ≤ D*R^3+4096*c^2*(R+1)^2 := by gcongr
    unfold β
    linarith only [g,show 0 ≤ c^2*S^4 by positivity]
  · have h1 := hr.trans large
    have g : (S+1)^2 ≤ 4*S^3 := by
      have k := pow_le_pow_left₀ (by positivity : 0 ≤ S+1) (show S+1 ≤ 2*S by linarith) 2
      linarith only [k,mul_le_mul_of_nonneg_left h1 (sq_nonneg S)]
    have h : 8*(D+16384*c^2) ≤ S*c^2 :=
      (div_le_iff₀ (by positivity : 0 < c^2)).mp ((le_max_right _ _).trans large)
    linarith only [hp,mul_le_mul_of_nonneg_left g (sq_nonneg c),
      mul_le_mul_of_nonneg_right h (show 0 ≤ S^3 by positivity)]

/-- Complete the square against the width error r. -/
lemma sharpSquare6 {c D β q S r : ℝ} (hq : 0 < q)
    (cost : D*S^3+4096*c^2*(S+1)^2 ≤ c^2*S^4/8+β/4) :
    32*c/q*|r| *(S+1) ≤ r^2/16+(c*S^2/q)^2/8-D*S^3/q^2+(β/q^2)/4 := by
  rw [← sq_abs r]
  field_simp
  linarith only [cost,sq_nonneg (|r| *q - 256*c*(S+1))]

/-- For x in [0,1] bound the exponential by the square of a tangent at half
the argument. This retains a positive width gap even when x approaches one. -/
lemma sharpExp6 {x r d v b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hr : |r| ≤ 1)
    (hd : d ≤ 4*r^2) (hd0 : 0 ≤ d) (hv : 0 ≤ v) (hb : 0 ≤ b) :
    (1-r^2)*(1-x)+(r^2/16+x^2/8-v+b/4) ≤
      exp (-x-v+b-(1/64)*d) := by
  have hr' : r^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg r) hr 2
  have a : (1-x/2)^2 ≤ exp (-x) := by
    rw [show -x = -x/2 + -x/2 by ring,exp_add,← sq]
    exact pow_le_pow_left₀ (by linarith) (by linarith only [add_one_le_exp (-x/2)]) 2
  have lo : 1/4 ≤ exp (-x) := by
    linarith only [a,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (show 1/2 ≤ 1-x/2 by linarith) 2]
  have hi := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have slack : (1-r^2)*(1-x)+r^2/8+x^2/8 ≤ exp (-x) := by
    have k := mul_nonneg (sq_nonneg (1-x)) (sq_nonneg r)
    have t := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hr')
    have u := mul_nonneg (sub_nonneg.mpr hx') (sq_nonneg r)
    linarith only [a,k,t,u]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-v+b-(1/64)*d)) (exp_pos (-x)).le
  rw [← exp_add,show -x+(-v+b-(1/64)*d) = -x-v+b-(1/64)*d by ring] at h
  linarith only [h,slack,hd,mul_le_mul_of_nonneg_right lo hb,
    mul_le_mul_of_nonneg_right hi hv,mul_le_mul_of_nonneg_right hi hd0]

lemma sharpRaw6 {c D β q S T : ℝ} (hc : 0 < c) (hd : 0 < D) (hb : 0 < β)
    (cost : D*S^3+4096*c^2*(S+1)^2 ≤ c^2*S^4/8+β/4)
    (hq : 0 < q) (qs : c*S^2 ≤ q) (hs : 0 ≤ S) (ht : 0 ≤ T) :
    4*exp (-T)*((1-c/q*poly6 S) - exp (-T)*(1-c/q*poly6 (S+T))) ≤
      exp (-(c*S^2/q)-D*S^3/q^2+β/q^2-(1/64)*min 1 ((T-log 2)^2)) := by
  let r := 2*exp (-T)-1
  have g := quadraticGap6 hs ht
  have w := widthGap6 ht
  dsimp only at g w
  have sg := mul_le_mul_of_nonneg_left g hc.le
  refine le_trans ?_ (sharpExp6 (by positivity) ((div_le_one hq).mpr qs) w.1
    w.2.2 (le_min zero_le_one (sq_nonneg _)) (by positivity) (by positivity))
  apply le_trans _ (add_le_add_right (sharpSquare6 (r:=r) hq cost) _)
  unfold r
  field_simp
  rw [mul_comm (exp (-T)) 2]
  linarith only [sg]

/-- A scalar cell bound at the exact quadratic coefficient with no
coefficient gap. The penalty is universal, and β only depends on c,D. -/
theorem exactScalar6 {h : ℝ → ℝ} {c D Z : ℝ} (hc : 0 < c) (hd : 0 < D)
    (hz : 0 < Z) (hh : ∀ s ∈ Set.Icc 0 Z, h s ≤ 2*s+c*s^2+D*s^3) :
    ∃ γ β : ℝ, 0 < γ ∧ 0 < β ∧ ∀ᶠ q in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      tail6 c q s - tail6 c q t ≤
      (1/4)*exp (q*(t-h s)+β/q^2 - γ*min 1 ((q*(t-s)-log 2)^2)) := by
  obtain ⟨β,hb,cost⟩ := sharpSurplus6 hc hd
  refine ⟨1/64,β,by norm_num,hb,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1/(c*Z^2))] with q hq a
  have stop : 1 ≤ c*q*Z^2 := by
    rw [div_le_iff₀ (by positivity)] at a
    linarith only [a]
  intro s t hs hst
  by_cases zero : 1-c/q*poly6 (q*s) ≤ 0
  · have z : tail6 c q s = 0 := by rw [tail6,max_eq_left zero,mul_zero]
    rw [z]
    exact le_trans (sub_nonpos.mpr (tail6_nonneg c q t)) (by positivity)
  have pos := lt_of_not_ge zero
  have small : s ≤ Z := by
    by_contra! hZ
    have h1 : tail6 c q s ≤ tail6 c q Z := tail6_anti hc hq hz.le hs hZ.le
    rw [tail6_stop hc hq hz stop,tail6,max_eq_right pos.le] at h1
    exact (not_lt_of_ge h1) (mul_pos (exp_pos _) pos)
  have qs : c*(q*s)^2 ≤ q := by
    have ln : 0 ≤ log 2 := log_nonneg (by norm_num)
    have g : (q*s)^2 ≤ poly6 (q*s) := by
      unfold poly6
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    have lead : c/q*poly6 (q*s) < 1 := by linarith only [pos]
    rw [div_mul_eq_mul_div,div_lt_iff₀ hq,one_mul] at lead
    exact le_trans (mul_le_mul_of_nonneg_left g hc.le) lead.le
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
    _ ≤ exp (-q*s)*((1-c/q*poly6 (q*s)) - exp (-T)*(1-c/q*poly6 (q*s+T))) := by
      rw [tail6,max_eq_right pos.le,tail6,et,show q*s+T = q*t by unfold T; ring,
        mul_sub (exp (-q*s)) (1-c/q*poly6 (q*s)),← mul_assoc (exp (-q*s)) (exp (-T))]
      apply sub_le_sub_left
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    _ = 1/4*exp (T-q*s)*(4*exp (-T)*
        ((1-c/q*poly6 (q*s)) - exp (-T)*(1-c/q*poly6 (q*s+T)))) := by
      rw [← mul_assoc,id]
    _ ≤ 1/4*exp (T-q*s)*exp (-(c*(q*s)^2/q)-D*(q*s)^3/q^2+β/q^2-(1/64)*min 1 ((T-log 2)^2)) :=
      mul_le_mul_of_nonneg_left
        (sharpRaw6 hc hd hb (cost _ (mul_nonneg hq.le hs)) hq qs (mul_nonneg hq.le hs) ht) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc,← exp_add]
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
      unfold T
      rw [show c*(q*s)^2/q = c*q*s^2 by field_simp,
        show D*(q*s)^3/q^2 = D*q*s^3 by field_simp]
      linarith only [mul_le_mul_of_nonneg_left (hh s ⟨hs,small⟩) hq.le]

#print axioms sharpSurplus6
#print axioms sharpSquare6
#print axioms sharpExp6
#print axioms sharpRaw6
#print axioms exactScalar6
end ArcCost.Endpoint
end
