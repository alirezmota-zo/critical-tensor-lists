import Mathlib

/-! Inversion theorem for the joint logarithmic covering estimate.
N is log count in nats, B is log budget in nats. -/
open Filter Topology Real
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1000000

def depth (δ : ℝ) := log (-log δ)
def cap (x : ℝ) := exp (-exp x)

lemma depth_cap (x : ℝ) : depth (cap x) = x := by
  simp [depth,cap]
lemma cap_depth {d : ℝ} (hd : 0 < d) (h1 : d < 1) : cap (depth d) = d := by
  rw [depth,cap,Real.exp_log (neg_pos.mpr (Real.log_neg hd h1)),neg_neg,exp_log hd]

lemma cap_anti : StrictAnti cap := fun _ _ h =>
  exp_lt_exp.mpr (neg_lt_neg (exp_lt_exp.mpr h))

lemma cap_zero : Tendsto cap atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp tendsto_exp_atTop

/-- Uniform error estimate, with δ = exp(-exp x). -/
def Joint (N : ℕ → ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∃ T : ℝ, ∀ n ≥ n₀, ∀ x ≥ T,
    (n:ℝ)*(c-ε)+x ≤ N n (cap x) ∧ N n (cap x) ≤ (n:ℝ)*(c+ε)+x

variable {N : ℕ → ℝ → ℝ} {c r : ℝ} {B E : ℕ → ℝ}

/-- Strictly below threshold there is an eventual positive gap. -/
theorem below (joint : Joint N c)
    (inv : ∀ n x, E n ≤ cap x ↔ N n (cap x) ≤ B n)
    (rate : Tendsto (fun n => B n / n) atTop (𝓝 r))
    (hr : r < c) : ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, d < E n := by
  obtain ⟨t,hrt,htc⟩ := exists_between hr
  obtain ⟨n₀,T,h⟩ := joint (c-t) (by linarith)
  let x := max T 0
  refine ⟨cap x,exp_pos _,?_⟩
  filter_upwards [eventually_ge_atTop n₀,eventually_gt_atTop 0,
    rate.eventually_lt_const hrt] with n hn hn' hb
  have hm : (0:ℝ) < n := by exact_mod_cast hn'
  have hu := (div_lt_iff₀ hm).mp hb
  rw [← not_le,inv]
  have hl := (h n hn x (le_max_left _ _)).1
  have hx : 0 ≤ x := le_max_right _ _
  linarith

/-- The prescribed budget suffices on any sequence of dimensions tending
to infinity where the rate is strictly supercritical. -/
theorem spend (joint : Joint N c) {n : ℕ → ℕ}
    (dim : Tendsto n atTop atTop)
    (rate : Tendsto (fun j => B j / n j) atTop (𝓝 r))
    (hr : c < r) (x : ℝ) :
    ∃ y : ℝ, x ≤ y ∧ ∀ᶠ j in atTop, N (n j) (cap y) ≤ B j := by
  obtain ⟨t,hct,htr⟩ := exists_between hr
  obtain ⟨n₀,T,h⟩ := joint (t-c) (by linarith)
  let y := max T x
  have hdim : Tendsto (fun j => (n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp dim
  have hy : Tendsto (fun j => y / (n j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdim
  have hrate := rate.sub hy
  rw [sub_zero] at hrate
  refine ⟨y,le_max_right _ _,?_⟩
  filter_upwards [dim.eventually (eventually_ge_atTop n₀),
    hdim.eventually (eventually_gt_atTop 0),
    hrate.eventually_const_lt htr] with j hj hpos hb
  rw [← sub_div] at hb
  have ht := (lt_div_iff₀ hpos).mp hb
  have hu := (h (n j) hj y (le_max_left _ _)).2
  linarith

theorem above (joint : Joint N c)
    (inv : ∀ n x, E n ≤ cap x ↔ N n (cap x) ≤ B n)
    (pos : ∀ n, 0 < E n)
    (rate : Tendsto (fun n => B n / n) atTop (𝓝 r))
    (hr : c < r) :
    Tendsto E atTop (𝓝 0) ∧
    Tendsto (fun n => depth (E n)/n) atTop (𝓝 (r-c)) := by
  have hzero : Tendsto E atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun b hb => Eventually.of_forall (fun n => hb.trans (pos n)),?_⟩
    intro b hb
    obtain ⟨x,hx⟩ := (cap_zero.eventually_lt_const hb).exists
    obtain ⟨y,hxy,hy⟩ := spend joint (B := B) tendsto_id rate hr x
    filter_upwards [hy] with n hn
    exact ((inv n y).mpr hn).trans_lt ((cap_anti.antitone hxy).trans_lt hx)
  refine ⟨hzero,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨n₀,T,h⟩ := joint (ε/4) hε'
  have hlim : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop n₀,eventually_gt_atTop 0,
    hzero.eventually_lt_const (show 0 < cap T from exp_pos _),
    hzero.eventually_lt_const zero_lt_one,hlim.eventually_lt_const hε',
    rate.eventually_const_lt (show r-ε/4 < r by linarith),
    rate.eventually_lt_const (show r < r+ε/4 by linarith)]
    with n hn hn' ht hu h1 hb hb'
  have hm : (0:ℝ) < n := by exact_mod_cast hn'
  have hback := cap_depth (pos n) hu
  have hx : T < depth (E n) := by
    by_contra! hh
    exact (not_le.mpr (hback.trans_lt ht)) (cap_anti.antitone hh)
  have hlo := (h n hn _ hx.le).1.trans ((inv n _).mp hback.ge)
  have hhi : B n < (n:ℝ)*(c+ε/4)+(depth (E n)+1) := by
    have hlt : cap (depth (E n)+1) < E n :=
      (cap_anti (lt_add_one _)).trans_eq hback
    have hbad := mt (inv n _).mpr (not_le.mpr hlt)
    exact (lt_of_not_ge hbad).trans_le (h n hn _ (by linarith)).2
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hm]
    linarith only [hhi,(lt_div_iff₀ hm).mp hb,(div_lt_iff₀ hm).mp h1,
      mul_pos hm hε]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hm]
    linarith only [hlo,(div_lt_iff₀ hm).mp hb',mul_pos hm hε]

/-- At exactly the critical rate use a fraction of the coordinates for
the high-resolution cover, paying at most H per remaining coordinate. -/
theorem critical (joint : Joint N c) (hc : 0 < c)
    (pos : ∀ n, 0 ≤ E n)
    (rate : Tendsto (fun n => B n / n) atTop (𝓝 c))
    {H : ℝ} (hH : 0 < H)
    (pad : ∀ m n : ℕ, 0 < n → n ≤ m → ∀ x, N n (cap x) ≤ B m →
      (m:ℝ) * E m ≤ n * cap x + ((m:ℝ)-n)*H) :
    Tendsto E atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall (fun n => hb.trans_le (pos n)),?_⟩
  intro b hb
  obtain ⟨α,hα,hα'⟩ := exists_between (max_lt (show (0:ℝ)<1 by norm_num)
    (show 1-b/(2*H) < 1 from sub_lt_self _ (by positivity)))
  obtain ⟨hα0,hmargin⟩ := max_lt_iff.mp hα
  let n (m : ℕ) := ⌊α * (m:ℝ)⌋₊
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hα0)
  have fraction : Tendsto (fun m => (n m:ℝ)/m) atTop (𝓝 α) :=
    (tendsto_nat_floor_mul_div_atTop hα0.le).comp tendsto_natCast_atTop_atTop
  have hrate : Tendsto (fun m => B m / n m) atTop (𝓝 (c/α)) := by
    refine (rate.div fraction hα0.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (m:ℝ) ≠ 0 := by positivity
    exact div_div_div_cancel_right₀ hm' _ _
  have hr : c < c / α := (lt_div_iff₀ hα0).mpr (by nlinarith)
  obtain ⟨x,hx⟩ := (cap_zero.eventually_lt_const (show 0 < b/2 by positivity)).exists
  obtain ⟨y,hxy,hy⟩ := spend joint hn hrate hr x
  have hy' := (cap_anti.antitone hxy).trans_lt hx
  filter_upwards [hy,hn.eventually (eventually_gt_atTop 0),
    fraction.eventually_const_lt hmargin,eventually_gt_atTop 0] with m hm hm' hf hp
  have hp' : 0 < (m:ℝ) := by positivity
  have hnm : (n m:ℝ) ≤ m :=
    (Nat.floor_le (by positivity : 0 ≤ α*(m:ℝ))).trans (by nlinarith)
  have hcost := pad m (n m) hm' (by exact_mod_cast hnm) y hm
  have hsmall : ((m:ℝ)-n m)*H < (m:ℝ)*b/2 := by
    field_simp at hf
    linarith
  apply lt_of_mul_lt_mul_left _ hp'.le
  linarith only [hcost,hsmall,mul_le_mul_of_nonneg_right hnm (show 0 ≤ cap y from (exp_pos _).le),
    mul_lt_mul_of_pos_left hy' hp']

#print axioms below
#print axioms above
#print axioms critical
end ArcCost.Endpoint

