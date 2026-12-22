import PhysInverse

/-!
Dyadic integer budgets witnessing every positive crossover parameter.
The natural subtraction is eventually ordinary subtraction. The floor
costs less than one bit and its error tends to zero on the relevant scale.
-/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 1800000

def bitScale (m : ℕ) := sqrt ((m:ℝ)*log m)
def cutBits (ρ : ℝ) (m : ℕ) := ⌊ρ*bitScale m⌋₊
def budget (ρ : ℝ) (m : ℕ) : ℕ := 2^(2*m-cutBits ρ m)

lemma bitScaleTop : Tendsto bitScale atTop atTop := by
  apply Real.tendsto_sqrt_atTop.comp (f := fun m : ℕ => (m:ℝ)*log m)
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [log6_top.eventually (eventually_ge_atTop a),
    log6_top.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1] with m ha hl hm
  exact ha.trans (le_mul_of_one_le_left hl (by exact_mod_cast hm))

lemma bitScaleSq {m : ℕ} (h : 0 < log m) : (bitScale m)^2 = (m:ℝ)*log m :=
  sq_sqrt (by positivity)

lemma bitScaleSmall : Tendsto (fun m : ℕ => bitScale m/m) atTop (𝓝 0) := by
  have h := log6_small.sqrt
  rw [sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [log6_top.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with m hl hm
  have hs : 0 ≤ bitScale m/m := div_nonneg (sqrt_nonneg _) (Nat.cast_nonneg m)
  rw [← sqrt_sq hs,div_pow,bitScaleSq hl]
  congr 1
  field_simp

lemma bitScaleLog : Tendsto (fun m : ℕ => log m/bitScale m) atTop (𝓝 0) := by
  refine bitScaleSmall.congr' ?_
  filter_upwards [log6_top.eventually (eventually_gt_atTop 0),
    bitScaleTop.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with m hl hb hm
  rw [div_eq_div_iff (by positivity) hb.ne',←sq,bitScaleSq hl,mul_comm]

lemma cutBitsBound {ρ : ℝ} (hr : 0 < ρ) : ∀ᶠ m : ℕ in atTop, cutBits ρ m ≤ 2*m := by
  have h := bitScaleSmall.const_mul ρ
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const (show (0:ℝ)<2 by norm_num),eventually_gt_atTop 0]
    with m h0 hm
  rw [← mul_div_assoc] at h0
  have l : (cutBits ρ m:ℝ) ≤ ρ*bitScale m :=
    Nat.floor_le (mul_nonneg hr.le (sqrt_nonneg _))
  have h1 := l.trans ((div_lt_iff₀ (by positivity : (0:ℝ) < m)).mp h0).le
  exact_mod_cast h1

lemma cutBitsLimit {ρ : ℝ} (hr : 0 < ρ) :
    Tendsto (fun m => (cutBits ρ m:ℝ)/bitScale m) atTop (𝓝 ρ) := by
  have l := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop bitScaleTop
  have u := l.const_sub ρ
  rw [sub_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' u tendsto_const_nhds ?_ ?_
  · filter_upwards [bitScaleTop.eventually (eventually_gt_atTop 0)] with m hm
    have g : ρ*bitScale m < (cutBits ρ m:ℝ)+1 := Nat.lt_floor_add_one _
    field_simp
    linarith only [g]
  · filter_upwards [bitScaleTop.eventually (eventually_gt_atTop 0)] with m hm
    exact (div_le_iff₀ hm).mpr (Nat.floor_le (mul_nonneg hr.le hm.le))

lemma budgetLoss {ρ : ℝ} (hr : 0 < ρ) :
    ∀ᶠ m : ℕ in atTop,
      loss6 (budget ρ) m = (cutBits ρ m:ℝ)*log 2+(1/2)*log m := by
  have log4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  filter_upwards [cutBitsBound hr] with m hm
  unfold loss6 center6 budget
  rw [Nat.cast_pow,log_pow,Nat.cast_sub hm,log4]
  push_cast
  ring

lemma budgetScale {ρ : ℝ} (hr : 0 < ρ) :
    Tendsto (fun m => loss6 (budget ρ) m/bitScale m) atTop (𝓝 (ρ*log 2)) := by
  have h := ((cutBitsLimit hr).mul_const (log 2)).add (bitScaleLog.const_mul (1/2))
  rw [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [budgetLoss hr] with m hm
  rw [hm]
  ring

lemma budgetTop {ρ : ℝ} (hr : 0 < ρ) : Tendsto (loss6 (budget ρ)) atTop atTop := by
  refine ((budgetScale hr).pos_mul_atTop (by positivity) bitScaleTop).congr' ?_
  filter_upwards [bitScaleTop.eventually (eventually_gt_atTop 0)] with m hm
  exact div_mul_cancel₀ _ hm.ne'

lemma budgetLog {ρ : ℝ} (hr : 0 < ρ) :
    Tendsto (fun m : ℕ => log (loss6 (budget ρ) m)/log m) atTop (𝓝 (1/2)) := by
  have h0 : Tendsto (fun m : ℕ => log (log m)/log m) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log6_top
  have h1 := ((budgetScale hr).log (by positivity)).div_atTop log6_top
  have h := h1.add ((h0.const_add 1).div_const 2)
  rw [add_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [(budgetTop hr).eventually (eventually_gt_atTop 0),
    bitScaleTop.eventually (eventually_gt_atTop 0),
    log6_top.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with m hs hb hl hm
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have e := congrArg Real.log (bitScaleSq hl)
  rw [Real.log_pow,Real.log_mul hp.ne' hl.ne'] at e
  norm_num at e
  rw [Real.log_div hs.ne' hb.ne']
  field_simp
  linarith only [e]

lemma budgetRatio {ρ : ℝ} (hr : 0 < ρ) :
    Tendsto (fun m : ℕ => (loss6 (budget ρ) m)^2/(m*log (loss6 (budget ρ) m)))
      atTop (𝓝 (2*(ρ*log 2)^2)) := by
  have h := ((budgetScale hr).pow 2).div (budgetLog hr) (by norm_num)
  rw [show (ρ*log 2)^2/(1/2) = 2*(ρ*log 2)^2 by ring] at h
  refine h.congr' ?_
  filter_upwards [log6_top.eventually (eventually_gt_atTop 0),
    (budgetTop hr).eventually (eventually_gt_atTop 1),eventually_gt_atTop 0] with m hl hs hm
  have hls := Real.log_pos hs
  rw [Pi.div_apply,div_pow,bitScaleSq hl]
  field_simp

/-- The first four components supply all budget and parameter assumptions
of `crossover`, and the last component records sublinearity. -/
theorem budgetData {ρ : ℝ} (hr : 0 < ρ) :
    (∀ᶠ m : ℕ in atTop, 0 < budget ρ m) ∧
    Tendsto (loss6 (budget ρ)) atTop atTop ∧
    0 < 2*(ρ*log 2)^2 ∧
    Tendsto (fun m : ℕ => (loss6 (budget ρ) m)^2/(m*log (loss6 (budget ρ) m)))
      atTop (𝓝 (2*(ρ*log 2)^2)) ∧
    Tendsto (fun m : ℕ => loss6 (budget ρ) m/m) atTop (𝓝 0) := by
  have ht : 0 < 2*(ρ*log 2)^2 := by positivity
  exact ⟨Eventually.of_forall (fun m => by unfold budget; positivity),
    budgetTop hr, ht, budgetRatio hr, (regimeOfCrossover (budgetTop hr) ht (budgetRatio hr)).small⟩

#print axioms budgetData
end ArcCost.Endpoint.MD
end

