import LProbe
/-!
The two diverging logarithmic terms cancel on each fixed probe, up to
a residual with an explicit limit independent of the probe displacement.
-/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.CritInv
set_option maxHeartbeats 2100000
variable {ρ r : ℝ}

lemma crossSmall :
    Tendsto (fun m : ℕ => (bitScale m*log m)/m) atTop (𝓝 0) := by
  have h := (logPower 3).sqrt
  rw [sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [log6_top.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with m hl hm
  have hs : 0 ≤ bitScale m * log m / m :=
    div_nonneg (mul_nonneg (sqrt_nonneg _) hl.le) (Nat.cast_nonneg m)
  rw [← sqrt_sq hs,div_pow,mul_pow,bitScaleSq hl]
  congr 1
  field_simp

lemma quadShift (hρ : 0 < ρ) (hr : 0 < r) (B : ℝ) :
    Tendsto (fun m : ℕ => (trialX ρ r B m)^2/m - (factor ρ r)^2*log m) atTop (𝓝 0) := by
  have h := (((offset hρ hr B).mul ((ratio hρ hr B).add_const (factor ρ r))).mul crossSmall)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [bitScaleTop.eventually (eventually_gt_atTop 0),
    log6_top.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with m hb hl hm
  field_simp
  linear_combination -(factor ρ r)^2 * bitScaleSq hl

lemma logShift (hρ : 0 < ρ) (hr : 0 < r) (B : ℝ) :
    Tendsto (fun m : ℕ => log (trialX ρ r B m) - (log m+log (log m))/2)
      atTop (𝓝 (log (factor ρ r))) := by
  refine ((ratio hρ hr B).log (factorPos hρ hr).ne').congr' ?_
  filter_upwards [(largeX hρ hr B).eventually (eventually_gt_atTop 0),
    bitScaleTop.eventually (eventually_gt_atTop 0),
    log6_top.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with m hx hb hl hm
  have hp : (0:ℝ) < m := by positivity
  have e := congrArg Real.log (bitScaleSq hl)
  rw [Real.log_pow,Real.log_mul hp.ne' hl.ne'] at e
  norm_num at e
  rw [Real.log_div hx.ne' hb.ne']
  linarith only [e]

lemma criticalEq (p : Physical) (hk : p.κ = 2) :
    coeff p.c6 (physicalD p) * (factor (1*criticalBits p) (rate6 p.c6))^2 = 1/4 := by
  have hr := rate6_pos p.c6_pos
  have hg := positive p hk
  have hu : 0 < log 2 := by positivity
  unfold factor criticalBits
  rw [one_mul,div_pow,mul_pow,div_pow,mul_pow,sq_sqrt hg.le]
  field_simp
  ring

def probeX (p : Physical) := trialX (1*criticalBits p) (rate6 p.c6)

def shift (p : Physical) := -(1/2)*log (factor (1*criticalBits p) (rate6 p.c6))

def residual (p : Physical) (B : ℝ) (m : ℕ) :=
  coeff p.c6 (physicalD p)*((probeX p B m)^2/m) + log (log m)/4 - (1/2)*log (probeX p B m)

lemma residualLimit (p : Physical) (hk : p.κ = 2) (B : ℝ) :
    Tendsto (residual p B) atTop (𝓝 (shift p)) := by
  have hρ := mul_pos zero_lt_one (bitsPos p hk)
  have hr := rate6_pos p.c6_pos
  have h := ((quadShift hρ hr B).const_mul (coeff p.c6 (physicalD p))).sub
    ((logShift hρ hr B).const_mul (1/2))
  rw [mul_zero,zero_sub,←neg_mul] at h
  refine h.congr' ?_
  apply Eventually.of_forall
  intro m
  unfold residual probeX
  linear_combination -(log m)*criticalEq p hk

#print axioms quadShift
#print axioms residualLimit
end ArcCost.Endpoint.MD.CritInv
end
