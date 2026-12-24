import PhysPrice

/-! Invert the moderate-deviation count at trial radii determined by the
budget alone. The attained threshold transfers strict inequalities even
when the integer count has jumps. -/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 1800000

lemma Regime.toInfinity {s : ℕ → ℝ} (hs : Regime s) : Tendsto s atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [hs.large.eventually (eventually_ge_atTop a), hs.positive,
    hs.inBand zero_lt_one, eventually_gt_atTop 0] with m ha hp ht hm
  refine ha.trans ?_
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m), sq]
  exact mul_le_mul_of_nonneg_left (by simpa using ht) (zero_le_one.trans hp)

private def probe (r B : ℝ) (s : ℕ → ℝ) (m : ℕ) : ℝ :=
  (s m - (1/2)*log (s m) + B*((s m)^2/m))/r

private lemma probeRatio {s : ℕ → ℝ} (hs : Regime s) {r : ℝ} (hr : 0 < r) (B : ℝ) :
    Tendsto (fun m => probe r B s m / s m) atTop (𝓝 (1/r)) := by
  have hls : Tendsto (fun m => log (s m)/s m) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hs.toInfinity
  have hu := (((hls.const_mul (1/2)).const_sub 1).add (hs.small.const_mul B)).div_const r
  simp only [mul_zero, sub_zero, add_zero] at hu
  refine hu.congr' ?_
  filter_upwards [hs.positive, eventually_gt_atTop 0] with m hp hm
  have hsp := zero_lt_one.trans_le hp
  change (1-1/2*(log (s m)/s m)+B*(s m/m))/r = probe r B s m / s m
  unfold probe
  field_simp

private lemma probeRegime {s : ℕ → ℝ} (hs : Regime s) {r : ℝ} (hr : 0 < r) (B : ℝ) :
    Regime (probe r B s) := by
  have hp : 0 < 1/r := by positivity
  have hratio := probeRatio hs hr B
  constructor
  · have h : Tendsto (probe r B s) atTop atTop := by
      refine (hratio.pos_mul_atTop hp hs.toInfinity).congr' ?_
      filter_upwards [hs.positive] with m hm
      exact div_mul_cancel₀ _ (zero_lt_one.trans_le hm).ne'
    exact h.eventually (eventually_ge_atTop 1)
  · have h := hratio.mul hs.small
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hs.positive] with m hm
    exact div_mul_div_cancel₀ (zero_lt_one.trans_le hm).ne'
  · refine ((hratio.pow 2).pos_mul_atTop (pow_pos hp 2) hs.large).congr' ?_
    filter_upwards [hs.positive] with m hm
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero 2 (zero_lt_one.trans_le hm).ne')]

private lemma probeDelta (p : Physical) {L : ℕ → ℕ} (hs : Regime (loss6 L)) {A : ℝ}
    (counts : ∀ X : ℕ → ℝ, Regime X →
      Tendsto (fun m => dev p.Z p.h p.c6 m (X m)) atTop (𝓝 A)) (B : ℝ) :
    Tendsto (fun m : ℕ =>
      (countLog p.Z p.h m ((probe (rate6 p.c6) B (loss6 L) m / m)^2) - log (L m)) /
        ((loss6 L m)^2/m)) atTop (𝓝 (A/(rate6 p.c6)^2-B)) := by
  let r := rate6 p.c6
  let s := loss6 L
  let X := probe r B s
  have hr : 0 < r := rate6_pos p.c6_pos
  have hx : Regime X := probeRegime hs hr B
  have hratio := probeRatio hs hr B
  have hlog := (hratio.log (by positivity)).div_atTop hs.large
  have h := (((counts X hx).mul (hratio.pow 2)).sub (hlog.const_mul (1/2))).sub_const B
  rw [mul_zero, sub_zero, div_pow, one_pow, ← mul_div_assoc, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hx.positive, hs.positive, eventually_gt_atTop 0] with m h1 h2 hm
  have hxp : 0 < X m := zero_lt_one.trans_le h1
  have hsp : 0 < s m := zero_lt_one.trans_le h2
  have he : r*X m = s m - (1/2)*log (s m) + B*((s m)^2/m) := by
    unfold X probe
    rw [mul_div_cancel₀ _ hr.ne']
  change dev p.Z p.h p.c6 m (X m)*(X m/s m)^2 -
    1/2*(log (X m/s m)/((s m)^2/m))-B =
    (countLog p.Z p.h m ((X m/m)^2)-log (L m))/((s m)^2/m)
  unfold dev Wide.err
  rw [log_div hxp.ne' hsp.ne', show rate6 p.c6 = r from rfl, he,
    show center6 m = s m + log (L m) from (sub_add_cancel _ _).symm]
  field_simp
  ring

private lemma probeTest (p : Physical) {a b : ℕ} (H : p.Match a b) {L : ℕ → ℕ}
    (hl : ∀ᶠ m in atTop, 0 < L m) (hs : Regime (loss6 L)) (B : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      (rate6 p.c6*(m*sqrt (p.E6 a b L m)) - loss6 L m + (1/2)*log (loss6 L m)) /
        ((loss6 L m)^2/m) ≤ B ↔
      (countLog p.Z p.h m ((probe (rate6 p.c6) B (loss6 L) m / m)^2) - log (L m)) /
        ((loss6 L m)^2/m) ≤ 0 := by
  have hr := rate6_pos p.c6_pos
  filter_upwards [hl, eventually_gt_atTop 0, (probeRegime hs hr B).positive,
    hs.large.eventually (eventually_gt_atTop 0)] with m hL hm hx hw
  let x := probe (rate6 p.c6) B (loss6 L) m
  have inv : (m:ℝ)*sqrt (p.E6 a b L m) ≤ x ↔
      loss6 L m ≤ center6 m-countLog p.Z p.h m ((x/m)^2) := by
    rw [mul_comm]
    simpa only [div_one,mul_one] using
      p.invert6 H hm hL (zero_lt_one.trans_le hx) (show (0:ℝ) < 1 from zero_lt_one)
  have he : rate6 p.c6*x =
      loss6 L m - (1/2)*log (loss6 L m) + B*((loss6 L m)^2/m) :=
    mul_div_cancel₀ _ hr.ne'
  rw [div_le_iff₀ hw, div_le_iff₀ hw, zero_mul, sub_nonpos]
  refine Iff.trans (b := (m:ℝ)*sqrt (p.E6 a b L m) ≤ x) ?_ ?_
  · symm
    rw [← mul_le_mul_iff_right₀ hr, he]
    constructor <;> intro h <;> linarith only [h]
  · rw [inv, loss6, sub_le_sub_iff_left]

/-- The normalized inverse remainder tends to the count coefficient divided
by the square of the rate. No regularity in the list lengths is required. -/
theorem inversion (p : Physical) {a b : ℕ} (H : p.Match a b) {L : ℕ → ℕ}
    (hl : ∀ᶠ m in atTop, 0 < L m) (hs : Regime (loss6 L)) {A : ℝ}
    (counts : ∀ X : ℕ → ℝ, Regime X →
      Tendsto (fun m => dev p.Z p.h p.c6 m (X m)) atTop (𝓝 A)) :
    Tendsto (fun m : ℕ =>
      (rate6 p.c6*(m*sqrt (p.E6 a b L m)) - loss6 L m + (1/2)*log (loss6 L m)) /
        ((loss6 L m)^2/m)) atTop (𝓝 (A/(rate6 p.c6)^2)) := by
  apply tendsto_order.2
  constructor
  · intro B hB
    filter_upwards [probeTest p H hl hs B,
      (probeDelta p hs counts B).eventually_const_lt (sub_pos.mpr hB)] with m h h'
    exact lt_of_not_ge fun hle => h'.not_ge (h.mp hle)
  · intro B hB
    obtain ⟨b',hb',hb⟩ := exists_between hB
    filter_upwards [probeTest p H hl hs b',
      (probeDelta p hs counts b').eventually_lt_const (sub_neg.mpr hb')] with m h h'
    exact lt_of_le_of_lt (h.mpr h'.le) hb

#print axioms inversion

/-- At a positive finite crossover scale, divergence of the loss already
implies both size conditions for the moderate-deviation estimate. -/
lemma regimeOfCrossover {s : ℕ → ℝ} (hd : Tendsto s atTop atTop)
    {t : ℝ} (ht : 0 < t)
    (hc : Tendsto (fun m : ℕ => (s m)^2/(m*log (s m))) atTop (𝓝 t)) : Regime s := by
  have hls : Tendsto (fun m => log (s m)/s m) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hd
  constructor
  · exact hd.eventually (eventually_ge_atTop 1)
  · have h := hc.mul hls
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hd.eventually (eventually_gt_atTop 1)] with m hm
    have hp := log_pos hm
    have hs := zero_lt_one.trans hm
    field_simp
  · refine (hc.pos_mul_atTop ht (tendsto_log_atTop.comp hd)).congr' ?_
    filter_upwards [hd.eventually (eventually_gt_atTop 1)] with m hm
    have hp := log_pos hm
    change (s m)^2/(m*log (s m)) * log (s m) = _
    field_simp

/-- When the two corrections are on the same scale their coefficients add. -/
theorem crossover (p : Physical) {a b : ℕ} (H : p.Match a b) {L : ℕ → ℕ}
    (hl : ∀ᶠ m in atTop, 0 < L m) (hd : Tendsto (loss6 L) atTop atTop)
    {t : ℝ} (ht : 0 < t)
    (hc : Tendsto (fun m : ℕ => (loss6 L m)^2/(m*log (loss6 L m))) atTop (𝓝 t))
    {A : ℝ} (counts : ∀ X : ℕ → ℝ, Regime X →
      Tendsto (fun m => dev p.Z p.h p.c6 m (X m)) atTop (𝓝 A)) :
    Tendsto (fun m : ℕ =>
      (rate6 p.c6*(m*sqrt (p.E6 a b L m)) - loss6 L m) / log (loss6 L m))
      atTop (𝓝 (-1/2 + t*A/(rate6 p.c6)^2)) := by
  have h := ((inversion p H hl (regimeOfCrossover hd ht hc) counts).mul hc).sub_const (1/2)
  rw [show (-1:ℝ)/2 + t*A/(rate6 p.c6)^2 = A/(rate6 p.c6)^2*t - 1/2 by ring]
  refine h.congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 1), eventually_gt_atTop 0] with m hs hm
  have hp := log_pos hs
  have hsp := zero_lt_one.trans hs
  field_simp
  ring

#print axioms crossover

end ArcCost.Endpoint.MD
end
