import WideDefs

/-! Invert the wide count by comparing two trial radii with the attained
integer threshold. The error scale is evaluated at the loss, so neither
trial radius depends on the unknown excess. -/
open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.Wide
set_option maxHeartbeats 1800000

private def probe (r h s : ℝ) (m : ℕ) :=
  (s - (1/2)*log s + h*(1+s^2/m))/r

private lemma probeBand {s : ℕ → ℝ} (hd : Tendsto s atTop atTop)
    (hs : Tendsto (fun m => s m / m) atTop (𝓝 0))
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (h : ℝ) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ probe r h (s m) m ∧
      probe r h (s m) m ≤ t*m ∧
      |log (probe r h (s m) m) - log (s m)| ≤ |log (1/r)|+1 ∧
      1+(probe r h (s m) m)^2/m ≤ (1+(1/r+1)^2)*(1+(s m)^2/m) := by
  have hp : 0 < 1/r := by positivity
  have hls : Tendsto (fun m => log (s m)/s m) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hd
  have hratio : Tendsto (fun m => probe r h (s m) m / s m) atTop (𝓝 (1/r)) := by
    have hu := (((hls.const_mul (1/2)).const_sub 1).add
      ((hd.inv_tendsto_atTop.add hs).const_mul h)).div_const r
    simp only [mul_zero, sub_zero, add_zero] at hu
    refine hu.congr' ?_
    filter_upwards [hd.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with m hm hm'
    change (1-1/2*(log (s m)/s m)+h*((s m)⁻¹+s m/m))/r = probe r h (s m) m / s m
    unfold probe
    field_simp
  have hx : Tendsto (fun m => probe r h (s m) m) atTop atTop := by
    refine (hratio.pos_mul_atTop hp hd).congr' ?_
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with m hm
    exact div_mul_cancel₀ _ hm.ne'
  have hxm : Tendsto (fun m => probe r h (s m) m / m) atTop (𝓝 0) := by
    have hu := hratio.mul hs
    rw [mul_zero] at hu
    refine hu.congr' ?_
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with m hm
    exact div_mul_div_cancel₀ hm.ne'
  have hlog := (hratio.log hp.ne').abs
  filter_upwards [hd.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0,
    hx.eventually (eventually_ge_atTop 1), hxm.eventually_lt_const ht,
    hlog.eventually_lt_const (lt_add_one _), hratio.eventually_lt_const (lt_add_one _)]
      with m hm hm' hx' ht' he hu
  have hn : 0 < (m:ℝ) := by positivity
  have hx0 := zero_lt_one.trans_le hx'
  refine ⟨hx', ((div_lt_iff₀ hn).mp ht').le, ?_, ?_⟩
  · rw [← log_div hx0.ne' hm.ne']
    exact he.le
  · have hsq := pow_le_pow_left₀ hx0.le ((div_lt_iff₀ hm).mp hu).le 2
    refine (add_le_add (le_refl (1:ℝ)) (div_le_div_of_nonneg_right hsq hn.le)).trans ?_
    rw [mul_pow, mul_div_assoc]
    linarith only [sq_nonneg (1/r+1), show 0 ≤ (s m)^2/m by positivity]

/-- A count with error O(1 + x²/m) gives the signed logarithmic correction
with error O(1 + s²/m) for every diverging sublinear loss sequence s. -/
theorem invertWide (p : Physical) {a b : ℕ} (H : p.Match a b) {L : ℕ → ℕ}
    (hl : ∀ᶠ m in atTop, 0 < L m)
    (hd : Tendsto (loss6 L) atTop atTop)
    (hs : Tendsto (fun m : ℕ => loss6 L m / m) atTop (𝓝 0))
    (counts : ∃ t R : ℝ, 0 < t ∧ 0 < R ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ,
      1 ≤ x → x ≤ t*m → |err p.Z p.h p.c6 m x| ≤ R*(1+x^2/m)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ m : ℕ in atTop,
      |rate6 p.c6*(m*sqrt (p.E6 a b L m)) - loss6 L m + (1/2)*log (loss6 L m)| ≤
        B*(1+(loss6 L m)^2/m) := by
  obtain ⟨t,R,ht,hR,hcount⟩ := counts
  let r := rate6 p.c6
  have hr : 0 < r := rate6_pos p.c6_pos
  let C := R*(1+(1/r+1)^2)
  let D := |log (1/r)|+1
  let B := C+D/2+1
  have hD : 0 < D := by unfold D; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨B, by unfold B; positivity, ?_⟩
  filter_upwards [hl, eventually_gt_atTop 0, hcount,
    probeBand hd hs hr ht (-B), probeBand hd hs hr ht B] with m hL hm hc hminus hplus
  let s := loss6 L m
  let w := 1+s^2/m
  let x := probe r (-B) s m
  let y := probe r B s m
  obtain ⟨hx,hxt,hxlog,hxw⟩ := hminus
  obtain ⟨hy,hyt,hylog,hyw⟩ := hplus
  have hxm : r*x = s-(1/2)*log s-B*w := by
    unfold x probe w
    rw [mul_div_cancel₀ _ hr.ne']
    ring
  have hym : r*y = s-(1/2)*log s+B*w := by
    unfold y probe w
    rw [mul_div_cancel₀ _ hr.ne']
  have hw : 1 ≤ w := le_add_of_nonneg_right (by positivity)
  have hB : C*w + D/2 < B*w := by
    unfold B
    linarith only [hw, mul_le_mul_of_nonneg_left hw hD.le]
  have inv (z : ℝ) (hz : 1 ≤ z) :
      (m:ℝ)*sqrt (p.E6 a b L m) ≤ z ↔
      s ≤ center6 m-countLog p.Z p.h m ((z/m)^2) := by
    rw [mul_comm]
    simpa only [div_one,mul_one] using
      p.invert6 H hm hL (zero_lt_one.trans_le hz) (show (0:ℝ) < 1 from zero_lt_one)
  have bound (z : ℝ) (hz : 1 ≤ z) (hzt : z ≤ t*m)
      (hzw : 1+z^2/m ≤ (1+(1/r+1)^2)*w) :
      |countLog p.Z p.h m ((z/m)^2)-center6 m+(1/2)*log z+r*z| ≤ C*w := by
    refine (hc z hz hzt).trans ?_
    unfold C
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hzw hR.le
  have hx' : x ≤ (m:ℝ)*sqrt (p.E6 a b L m) := by
    have hcx := (abs_le.mp (bound x hx hxt hxw)).1
    have he : log x - log s ≤ D := (abs_le.mp hxlog).2
    refine le_of_not_ge fun bad => ?_
    have hb := (inv x hx).mp bad
    linarith only [hb,hcx,hxm,he,hB]
  have hy' : (m:ℝ)*sqrt (p.E6 a b L m) ≤ y := by
    have hcy := (abs_le.mp (bound y hy hyt hyw)).2
    have he : -D ≤ log y - log s := (abs_le.mp hylog).1
    apply (inv y hy).mpr
    linarith only [hcy,hym,he,hB]
  change |r*((m:ℝ)*sqrt (p.E6 a b L m))-s+(1/2)*log s| ≤ B*w
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left hx' hr.le,hxm],
    by linarith only [mul_le_mul_of_nonneg_left hy' hr.le,hym]⟩

#print axioms invertWide

/-- A fixed bound on s²/m suffices for a bounded inverse remainder. -/
theorem invertWideBounded (p : Physical) {a b : ℕ} (H : p.Match a b) {L : ℕ → ℕ}
    (hl : ∀ᶠ m in atTop, 0 < L m)
    (hd : Tendsto (loss6 L) atTop atTop)
    {C : ℝ} (hc : ∀ᶠ m : ℕ in atTop, (loss6 L m)^2 ≤ C*m)
    (counts : ∃ t R : ℝ, 0 < t ∧ 0 < R ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ,
      1 ≤ x → x ≤ t*m → |err p.Z p.h p.c6 m x| ≤ R*(1+x^2/m)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m : ℕ in atTop,
      |rate6 p.c6*(m*sqrt (p.E6 a b L m)) - loss6 L m + (1/2)*log (loss6 L m)| ≤ A := by
  have hs : Tendsto (fun m : ℕ => loss6 L m / m) atTop (𝓝 0) := by
    have hu : Tendsto (fun m => C / loss6 L m) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using hd.inv_tendsto_atTop.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [hd.eventually (eventually_gt_atTop 0)] with m h
      exact div_nonneg h.le (Nat.cast_nonneg _)
    · filter_upwards [hd.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0, hc]
        with m h hm hC
      rw [div_le_div_iff₀ (by positivity : 0 < (m:ℝ)) h, ← sq]
      exact hC
  obtain ⟨B,hB,h⟩ := invertWide p H hl hd hs counts
  refine ⟨B*(1+|C|), by positivity, ?_⟩
  filter_upwards [h, hc, eventually_gt_atTop 0] with m hm hC hm'
  refine hm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hB.le)
  exact ((div_le_iff₀ (by positivity : 0 < (m:ℝ))).mpr hC).trans (le_abs_self C)

/-- If s²/(m log s) tends to zero, the inverse remainder divided by log s
tends to zero, even when s²/m is unbounded. -/
theorem invertWideSmall (p : Physical) {a b : ℕ} (H : p.Match a b) {L : ℕ → ℕ}
    (hl : ∀ᶠ m in atTop, 0 < L m)
    (hd : Tendsto (loss6 L) atTop atTop)
    (hsmall : Tendsto (fun m : ℕ => (loss6 L m)^2/(m*log (loss6 L m))) atTop (𝓝 0))
    (counts : ∃ t R : ℝ, 0 < t ∧ 0 < R ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ,
      1 ≤ x → x ≤ t*m → |err p.Z p.h p.c6 m x| ≤ R*(1+x^2/m)) :
    Tendsto (fun m : ℕ =>
      (rate6 p.c6*(m*sqrt (p.E6 a b L m)) - loss6 L m + (1/2)*log (loss6 L m)) /
        log (loss6 L m)) atTop (𝓝 0) := by
  have ht : Tendsto (fun m => log (loss6 L m)) atTop atTop := tendsto_log_atTop.comp hd
  have hs : Tendsto (fun m : ℕ => loss6 L m / m) atTop (𝓝 0) := by
    have hls : Tendsto (fun m => log (loss6 L m)/loss6 L m) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hd
    have hu := hsmall.mul hls
    rw [mul_zero] at hu
    refine hu.congr' ?_
    filter_upwards [hd.eventually (eventually_gt_atTop 0),
      ht.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with m h hlog hm
    field_simp
  obtain ⟨B,_,h⟩ := invertWide p H hl hd hs counts
  have hu : Tendsto (fun m : ℕ => B*(1+(loss6 L m)^2/m)/log (loss6 L m)) atTop (𝓝 0) := by
    have hv := (ht.inv_tendsto_atTop.add hsmall).const_mul B
    rw [add_zero, mul_zero] at hv
    refine hv.congr' ?_
    filter_upwards with m
    simp only [Pi.inv_apply, div_eq_mul_inv, mul_inv_rev]
    ring
  apply Metric.tendsto_nhds.2
  intro ε he
  filter_upwards [ht.eventually (eventually_gt_atTop 0), h, hu.eventually_lt_const he]
    with m hlog hb hε
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlog]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hb hlog.le) hε

/-- Within the preceding range the coefficient of log s is exactly −1/2. -/
theorem invertWideSlope (p : Physical) {a b : ℕ} (H : p.Match a b) {L : ℕ → ℕ}
    (hl : ∀ᶠ m in atTop, 0 < L m)
    (hd : Tendsto (loss6 L) atTop atTop)
    (hsmall : Tendsto (fun m : ℕ => (loss6 L m)^2/(m*log (loss6 L m))) atTop (𝓝 0))
    (counts : ∃ t R : ℝ, 0 < t ∧ 0 < R ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ,
      1 ≤ x → x ≤ t*m → |err p.Z p.h p.c6 m x| ≤ R*(1+x^2/m)) :
    Tendsto (fun m : ℕ =>
      (rate6 p.c6*(m*sqrt (p.E6 a b L m)) - loss6 L m) / log (loss6 L m))
      atTop (𝓝 (-(1/2))) := by
  have h := (invertWideSmall p H hl hd hsmall counts).sub_const (1/2)
  rw [zero_sub] at h
  refine h.congr' ?_
  have ht : Tendsto (fun m => log (loss6 L m)) atTop atTop := tendsto_log_atTop.comp hd
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with m hlog
  rw [add_div, mul_div_cancel_right₀ _ hlog.ne', add_sub_cancel_right]

#print axioms invertWideBounded
#print axioms invertWideSmall
#print axioms invertWideSlope
end ArcCost.Endpoint.Wide
end
