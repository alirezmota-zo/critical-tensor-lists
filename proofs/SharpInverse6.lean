import Moving6

/-! Invert a quantified counting estimate at the integer budget. Both
test radii use the actual loss sequence. Its cubic smallness ensures
they remain in the interval where the refined estimate is uniform. -/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.Physical
set_option maxHeartbeats 1800000

private def invProbe6 (r h s : ℝ) := (s-(1/2)*log s+h)/r

private lemma probeBand6 {s : ℕ → ℝ} (ht : Tendsto s atTop atTop)
    (hs : Tendsto (fun m => (s m)^3/m) atTop (𝓝 0))
    {r t : ℝ} (hr : 0 < r) (hf : 0 < t) (h : ℝ) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ invProbe6 r h (s m) ∧
      (invProbe6 r h (s m))^3 ≤ t*m ∧
      |log (invProbe6 r h (s m))-log (s m)| ≤ |log (1/r)|+1 := by
  have hp : 0 < 1/r := by positivity
  have hls : Tendsto (fun m => log (s m)/s m) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hratio : Tendsto (fun m => invProbe6 r h (s m)/s m) atTop (𝓝 (1/r)) := by
    have hu := (((hls.const_mul (1/2)).const_sub 1).add
      (ht.inv_tendsto_atTop.const_mul h)).div_const r
    simp only [mul_zero,sub_zero,add_zero] at hu
    refine hu.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with m hm
    change (1-1/2*(log (s m)/s m)+h*(s m)⁻¹)/r = invProbe6 r h (s m)/s m
    unfold invProbe6
    field_simp
  have hx : Tendsto (fun m => invProbe6 r h (s m)) atTop atTop := by
    refine (hratio.pos_mul_atTop hp ht).congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with m hm
    exact div_mul_cancel₀ _ hm.ne'
  have hx3 : Tendsto (fun m => (invProbe6 r h (s m))^3/m) atTop (𝓝 0) := by
    have hu := (hratio.pow 3).mul hs
    rw [mul_zero] at hu
    refine hu.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with m hm hm'
    field_simp
  have hlog := (hratio.log hp.ne').abs
  filter_upwards [ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0,
    hx.eventually (eventually_ge_atTop 1), hx3.eventually_lt_const hf,
    hlog.eventually_lt_const (lt_add_one _)] with m hm hm' hx' ht' he
  have hn : 0 < (m:ℝ) := by positivity
  have hx0 := zero_lt_one.trans_le hx'
  refine ⟨hx',((div_lt_iff₀ hn).mp ht').le,?_⟩
  rw [← log_div hx0.ne' hm.ne']
  exact he.le

theorem invertSharp6 (p : Physical) {a b : ℕ} {L : ℕ → ℕ} (H : p.Match a b)
    (hl : ∀ᶠ m in atTop, 0 < L m)
    (ht : Tendsto (loss6 L) atTop atTop)
    (hs : Tendsto (fun m => (loss6 L m)^3/m) atTop (𝓝 0))
    (count : ∃ t R : ℝ, 0 < t ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ,
      1 ≤ x → x^3 ≤ t*m →
        |countLog p.Z p.h m ((x/m)^2) - center6 m + (1/2)*log x + rate6 p.c6*x| ≤ R) :
    ∃ A : ℝ, ∀ᶠ m : ℕ in atTop,
      |rate6 p.c6*(m*sqrt (p.E6 a b L m)) - loss6 L m + (1/2)*log (loss6 L m)| ≤ A := by
  obtain ⟨t,R,hf,hcount⟩ := count
  let r := rate6 p.c6
  have hr : 0 < r := rate6_pos p.c6_pos
  let A := R+(|log (1/r)|+1)/2+1
  refine ⟨A,?_⟩
  filter_upwards [hl,eventually_gt_atTop 0,hcount,
    probeBand6 ht hs hr hf (-A),probeBand6 ht hs hr hf A] with m hL hm hc hminus hplus
  let s := loss6 L m
  let x := invProbe6 r (-A) s
  let y := invProbe6 r A s
  obtain ⟨hx,hx3,hxlog⟩ := hminus
  obtain ⟨hy,hy3,hylog⟩ := hplus
  have hxm : r*x = s-(1/2)*log s-A := by
    unfold x invProbe6
    rw [mul_div_cancel₀ _ hr.ne']
    ring
  have hym : r*y = s-(1/2)*log s+A := by
    unfold y invProbe6
    rw [mul_div_cancel₀ _ hr.ne']
  have inv (z : ℝ) (hz : 1 ≤ z) :
      (m:ℝ)*sqrt (p.E6 a b L m) ≤ z ↔
      s ≤ center6 m-countLog p.Z p.h m ((z/m)^2) := by
    rw [mul_comm]
    simpa only [div_one,mul_one] using
      p.invert6 H hm hL (zero_lt_one.trans_le hz) (show (0:ℝ) < 1 from zero_lt_one)
  have hx' : x ≤ (m:ℝ)*sqrt (p.E6 a b L m) := by
    have hcx : -R ≤ countLog p.Z p.h m ((x/m)^2)-center6 m+(1/2)*log x+r*x :=
      (abs_le.mp (hc x hx hx3)).1
    have he : log x - log s ≤ |log (1/r)|+1 := (abs_le.mp hxlog).2
    refine le_of_not_ge fun bad => ?_
    have hb := (inv x hx).mp bad
    have hA : A = R+(|log (1/r)|+1)/2+1 := rfl
    linarith only [hb,hcx,hxm,he,hA]
  have hy' : (m:ℝ)*sqrt (p.E6 a b L m) ≤ y := by
    have hcy : countLog p.Z p.h m ((y/m)^2)-center6 m+(1/2)*log y+r*y ≤ R :=
      (abs_le.mp (hc y hy hy3)).2
    have he : -(|log (1/r)|+1) ≤ log y - log s := (abs_le.mp hylog).1
    apply (inv y hy).mpr
    have hA : A = R+(|log (1/r)|+1)/2+1 := rfl
    linarith only [hcy,hym,he,hA]
  change |r*((m:ℝ)*sqrt (p.E6 a b L m))-s+(1/2)*log s| ≤ A
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left hx' hr.le,hxm],
    by linarith only [mul_le_mul_of_nonneg_left hy' hr.le,hym]⟩

#print axioms invertSharp6
end ArcCost.Endpoint.Physical
end
