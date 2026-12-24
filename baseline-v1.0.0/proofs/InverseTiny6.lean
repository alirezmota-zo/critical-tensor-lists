import UniformTiny6

/-! Inversion at and above the counting center. Comparison is at finite
integer budgets. Both test radii depend on the actual log budget. -/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.Physical
set_option maxHeartbeats 1600000

variable (p : Physical) {a b : ℕ} {L : ℕ → ℕ} {m : ℕ}

lemma scaledThreshold6 (H : p.Match a b) (hm : 0 < m) (hl : 0 < L m)
    {x : ℝ} (hx : 0 < x) :
    (m:ℝ)^2 * p.E6 a b L m ≤ x^2 ↔
      countLog p.Z p.h m ((x/m)^2) ≤ log (L m) := by
  let _ : NeZero (L m) := ⟨hl.ne'⟩
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < (m:ℝ)^2),← div_pow,E6,
    p.threshold H hm (by positivity),Fintype.card_fin]

private def test6 (y : ℝ) := exp (1-exp y)

private lemma test_pos6 (y : ℝ) : 0 < test6 y := exp_pos _

private lemma test_le6 {y : ℝ} (hy : 0 ≤ y) : test6 y ≤ 1 :=
  exp_le_one_iff.mpr (sub_nonpos.mpr (one_le_exp_iff.mpr hy))

private lemma test_eq6 (y : ℝ) : log (1-log (test6 y)) = y := by
  rw [test6,log_exp,sub_sub_cancel,log_exp]

private lemma test_log6 (y : ℝ) : log ((test6 y)^2) = 2*(1-exp y) := by
  rw [test6,log_pow,log_exp]
  norm_num

/-- Each fixed two-sided band about the center gives upper and lower
positive constants for the scaled cost. -/
theorem bounded6 (H : p.Match a b) (hk : p.κ = 2) (hl : ∀ᶠ m in atTop, 0 < L m)
    {B : ℝ} (hb : 0 < B) (hd : ∀ᶠ m in atTop, |loss6 L m| ≤ B) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ᶠ m : ℕ in atTop,
      u ≤ (m:ℝ)^2 * p.E6 a b L m ∧ (m:ℝ)^2 * p.E6 a b L m ≤ v := by
  have hc := p.curve6 hk
  have hr := half_pos (rate6_pos p.c6_pos)
  obtain ⟨R,hR,small⟩ := tiny6 hc
  obtain ⟨t,C,ht,large⟩ := uniform6 hc hr
  let y := B+R+1
  let x := max 1 ((B+C)/(rate6 p.c6/2))
  have hy : 0 ≤ y := by unfold y; positivity
  have hx : 1 ≤ x := le_max_left _ _
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hrate : B+C ≤ x*(rate6 p.c6/2) :=
    (div_le_iff₀ hr).mp (le_max_right _ _)
  have tn : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨(test6 y)^2,x^2,sq_pos_of_pos (test_pos6 y),sq_pos_of_pos hxp,?_⟩
  filter_upwards [hl,hd,small,large,eventually_gt_atTop 0,
    (tn.const_mul_atTop ht).eventually (eventually_ge_atTop x)] with m hL hB hs hg hm htm
  obtain ⟨hB₁,hB₂⟩ := abs_le.mp hB
  unfold loss6 at hB₁ hB₂
  constructor
  · have hs' := (abs_le.mp (hs (test6 y) (test_pos6 y) (test_le6 hy))).1
    rw [test_eq6] at hs'
    refine le_of_not_ge ?_
    intro bad
    have hc' := (p.scaledThreshold6 H hm hL (test_pos6 y)).mp bad
    unfold y at hs' hc'
    linarith only [hB₁,hs',hc']
  · apply (p.scaledThreshold6 H hm hL hxp).mpr
    have hg' := (abs_le.mp (hg x hx htm)).1
    linarith only [hg',hB₂,hrate]

/-- Once the signed loss tends to minus infinity, the negative log
of the scaled cost is comparable to the exponential surplus. -/
theorem surplus6 (H : p.Match a b) (hk : p.κ = 2) (hl : ∀ᶠ m in atTop, 0 < L m)
    (hd : Tendsto (loss6 L) atTop atBot) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ᶠ m : ℕ in atTop,
      u*exp (-loss6 L m) ≤ -log ((m:ℝ)^2 * p.E6 a b L m) ∧
      -log ((m:ℝ)^2 * p.E6 a b L m) ≤ v*exp (-loss6 L m) := by
  obtain ⟨R,hR,small⟩ := tiny6 (p.curve6 hk)
  refine ⟨exp (-R),2*exp (R+1),exp_pos _,by positivity,?_⟩
  filter_upwards [hl,small,eventually_gt_atTop 0,
    hd.eventually (eventually_le_atBot (-R-1))] with m hL hs hm hsur
  let y := -loss6 L m
  have hy : R+1 ≤ y := by unfold y; linarith only [hsur]
  have h₁ : 0 ≤ y-R := by linarith
  have h₂ : 0 ≤ y+R+1 := by linarith
  have hlo : (test6 (y+R+1))^2 < (m:ℝ)^2 * p.E6 a b L m := by
    have hs' := (abs_le.mp (hs _ (test_pos6 _) (test_le6 h₂))).1
    rw [test_eq6] at hs'
    refine lt_of_not_ge ?_
    intro bad
    have hc := (p.scaledThreshold6 H hm hL (test_pos6 (y+R+1))).mp bad
    have he : y = log (L m) - center6 m := by unfold y loss6; ring
    linarith only [hs',hc,he]
  have hup : (m:ℝ)^2 * p.E6 a b L m ≤ (test6 (y-R))^2 := by
    apply (p.scaledThreshold6 H hm hL (test_pos6 (y-R))).mpr
    have hs' := (abs_le.mp (hs _ (test_pos6 _) (test_le6 h₁))).2
    rw [test_eq6] at hs'
    have he : y = log (L m) - center6 m := by unfold y loss6; ring
    linarith only [hs',he]
  have hp := sq_pos_of_pos (test_pos6 (y+R+1))
  have loglo := log_le_log hp hlo.le
  have loghi := log_le_log (hp.trans hlo) hup
  rw [test_log6] at loglo loghi
  constructor
  · have he : exp (-R)*exp (-loss6 L m) = exp (y-R) := by
      rw [← exp_add]
      unfold y
      congr 1
      ring
    rw [he]
    linarith only [loghi,hy,add_one_le_exp (y-R)]
  · have he : 2*exp (R+1)*exp (-loss6 L m) = 2*exp (y+R+1) := by
      rw [mul_assoc,← exp_add]
      unfold y
      congr 2
      ring
    rw [he]
    linarith only [loglo]

#print axioms scaledThreshold6
#print axioms bounded6
#print axioms surplus6
end ArcCost.Endpoint.Physical
end
