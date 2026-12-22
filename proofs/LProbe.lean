import CritLower
/-!
The critical probe and its scale for dyadic budgets. The centering uses
the actual floored budget, not a continuous replacement. The signed
floor error is kept until after normalization by log m.
-/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.CritInv
set_option maxHeartbeats 2200000

def trialX (ρ r B : ℝ) (m : ℕ) :=
  (loss6 (budget ρ) m - log (log m)/4 + B)/r

def factor (ρ r : ℝ) := ρ * log 2/r

variable {ρ r : ℝ}

lemma factorPos (hρ : 0 < ρ) (hr : 0 < r) : 0 < factor ρ r := by
  unfold factor
  positivity

lemma floorSmall (hρ : 0 < ρ) :
    Tendsto (fun m : ℕ => ((cutBits ρ m:ℝ) - ρ*bitScale m)/log m) atTop (𝓝 0) := by
  have lo := (tendsto_const_nhds (x := (-1:ℝ))).div_atTop log6_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [log6_top.eventually (eventually_gt_atTop 0)] with m hm
    have h : ρ*bitScale m < (cutBits ρ m:ℝ)+1 := Nat.lt_floor_add_one _
    exact div_le_div_of_nonneg_right (by linarith only [h]) hm.le
  · filter_upwards [log6_top.eventually (eventually_gt_atTop 0)] with m hm
    have h : (cutBits ρ m:ℝ) ≤ ρ*bitScale m :=
      Nat.floor_le (mul_nonneg hρ.le (sqrt_nonneg _))
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hm.le

lemma offset (hρ : 0 < ρ) (hr : 0 < r) (B : ℝ) :
    Tendsto (fun m : ℕ => (trialX ρ r B m - factor ρ r * bitScale m)/log m)
      atTop (𝓝 ((1/2)/r)) := by
  have h0 : Tendsto (fun m : ℕ => log (log m)/log m) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log6_top
  have h1 := (tendsto_const_nhds (x:=B)).div_atTop log6_top
  have h := (((((floorSmall hρ).mul_const (log 2)).add_const (1/2)).sub
    (h0.div_const 4)).add h1).div_const r
  simp only [zero_mul,zero_add,zero_div,sub_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [budgetLoss hρ,log6_top.eventually (eventually_gt_atTop 0)] with m hm hl
  change (((cutBits ρ m:ℝ) - ρ*bitScale m)/log m * log 2 + 1/2 -
    (log (log m)/log m)/4 + B/log m)/r = _
  unfold trialX factor
  rw [hm]
  field_simp
  ring

lemma ratio (hρ : 0 < ρ) (hr : 0 < r) (B : ℝ) :
    Tendsto (fun m : ℕ => trialX ρ r B m / bitScale m) atTop (𝓝 (factor ρ r)) := by
  have h := (((offset hρ hr B).mul bitScaleLog).add_const (factor ρ r))
  rw [mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [log6_top.eventually (eventually_gt_atTop 0),
    bitScaleTop.eventually (eventually_gt_atTop 0)] with m hl hb
  field_simp
  ring

lemma largeX (hρ : 0 < ρ) (hr : 0 < r) (B : ℝ) :
    Tendsto (trialX ρ r B) atTop atTop := by
  refine ((ratio hρ hr B).pos_mul_atTop (factorPos hρ hr) bitScaleTop).congr' ?_
  filter_upwards [bitScaleTop.eventually (eventually_gt_atTop 0)] with m hb
  exact div_mul_cancel₀ _ hb.ne'

lemma logPower (n : ℕ) :
    Tendsto (fun m : ℕ => (log m)^n/(m:ℝ)) atTop (𝓝 0) := by
  have t := (isLittleO_log_rpow_rpow_atTop (n:ℝ) (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have l : Tendsto (fun q : ℝ => (log q)^n/q) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using t
  exact l.comp tendsto_natCast_atTop_atTop

lemma band (hρ : 0 < ρ) (hr : 0 < r) (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ trialX ρ r B m ∧ (trialX ρ r B m)^5 ≤ (m:ℝ)^3 := by
  have h := ((ratio hρ hr B).pow 10).mul (logPower 5)
  rw [mul_zero] at h
  filter_upwards [(largeX hρ hr B).eventually (eventually_ge_atTop 1),
    log6_top.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0,
    h.eventually_lt_const zero_lt_one] with m hx hl hm hy
  have hp : (0:ℝ) < m := by positivity
  change (trialX ρ r B m/bitScale m)^10*((log m)^5/(m:ℝ)) < 1 at hy
  rw [div_pow,show bitScale m ^ 10 = (bitScale m ^ 2)^5 by ring,bitScaleSq hl] at hy
  field_simp at hy
  exact ⟨hx, le_of_sq_le_sq (by linarith only [hy]) (by positivity)⟩

#print axioms offset
#print axioms ratio
#print axioms band
end ArcCost.Endpoint.MD.CritInv
end
