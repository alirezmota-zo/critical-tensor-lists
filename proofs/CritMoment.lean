import CritCommon
/- Finite untrimmed moment identities and expBound adapted from the frozen
   Physical PhysTilt.lean.  The fourth moment and the rational trim are new. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
namespace Refined
set_option maxHeartbeats 1800000
private def valTilt (a b z : ℝ) := a*(z-1)+b*(3-z^2)
def costTilt (a b : ℝ) := a^2 - 10*a*b + 33*b^2

lemma costTilt_nonneg (a b : ℝ) : 0 ≤ costTilt a b := by
  unfold costTilt
  linarith only [sq_nonneg (a-5*b), sq_nonneg b]

private lemma expBound {z η : ℝ} (hη : 0 ≤ η) (hz : z ≤ η) (hz' : z ≤ 1) :
    exp z ≤ 1+z+(1+η)*z^2/2 := by
  rcases le_total z 0 with h | h
  · have hp : 0 ≤ 1+z+z^2/2 := by nlinarith [sq_nonneg (1+z)]
    have he : exp z ≤ 1+z+z^2/2 := by
      rw [← neg_neg z, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), neg_neg]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (quadratic_le_exp_of_nonneg (neg_nonneg.mpr h)) hp)
      linarith only [show 0 ≤ z^4 by positivity]
    linarith only [he, mul_nonneg hη (sq_nonneg z)]
  · refine (exp_bound' h hz' zero_lt_three).trans ?_
    rw [show 3 = 1+1+1 from rfl]
    repeat rw [sum_range_succ]
    norm_num [Nat.factorial]
    linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg z), show 0 ≤ z^3 by positivity]

/- Residual of the geometric sum beyond a cutoff. The shifted score has
   mean M and centered coefficients a-2*b*z and b. -/
private def remainder (a b η t z : ℝ) : ℝ :=
  let M := a*z-b*(z^2+2*z)
  2*(1+t*M+(1+η)*t^2*(M^2/2 + costTilt (a-2*b*z) b))

private lemma remainder_nonneg (a b t z : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ remainder a b η t z := by
  let M := a*z-b*(z^2+2*z)
  have eq : remainder a b η t z = 1 + (1+t*M)^2 + η*(t*M)^2 +
      2*(1+η)*t^2*costTilt (a-2*b*z) b := by
    unfold remainder M
    ring
  rw [eq]
  have := costTilt_nonneg (a-2*b*z) b
  positivity

private lemma weightedSum (a b η t : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (1/2:ℝ)^j * (1+t*valTilt a b j+(1+η)*(t*valTilt a b j)^2/2) =
      2*(1+(1+η)*t^2*costTilt a b) - (1/2:ℝ)^n * remainder a b η t n := by
  induction n with
  | zero => simp [remainder]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, pow_succ (1/2:ℝ)]
    unfold remainder valTilt costTilt
    ring


def trVal (a b d z : ℝ) := a*(z-1)+b*(3-sqTrim d z)
def tune (a b : ℝ) := (3*b-a)*costTilt a b + 150*b
def weight (a b d : ℝ) (j : ℕ) := (1/2:ℝ)^(j+1) * exp (d*trVal a b d j)

private lemma fourSum (n : ℕ) :
    ∑ j ∈ range n, (1/2:ℝ)^(j+1)*(j:ℝ)^4 =
    75 - (1/2:ℝ)^n * ((n:ℝ)^4+4*n^3+18*n^2+52*n+75) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, pow_succ (1/2:ℝ)]
    ring

lemma trDelta (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (d j : ℝ) :
    trVal a b d j - valTilt a b j ≤ b*d^2*j^4 := by
  unfold trVal valTilt sqTrim
  field_simp
  linarith only [show 0 ≤ b * d^4 * j^6 by positivity]

variable {a b d : ℝ}
lemma massBound (ha : a ≤ 0) (hb : 0 ≤ b) (hd : 0 ≤ d) (hM : d*(3*b-a) ≤ 1/2) (n : ℕ) :
    ∑ j ∈ range n, weight a b d j ≤ exp (costTilt a b * d^2 + tune a b * d^3) := by
  let η := d*(3*b-a)
  have he : 0 ≤ η := mul_nonneg hd (by linarith)
  have hun (j : ℕ) : d*valTilt a b j ≤ η := by
    apply mul_le_mul_of_nonneg_left _ hd
    unfold valTilt
    linarith only [mul_nonpos_of_nonpos_of_nonneg ha (Nat.cast_nonneg (α:=ℝ) j),
      mul_nonneg hb (sq_nonneg (j:ℝ))]
  have htr (j : ℕ) : exp (d*trVal a b d j) ≤ 2 := by
    have hz : d*trVal a b d j ≤ d*(3*b-a) := by
      apply mul_le_mul_of_nonneg_left _ hd
      unfold trVal
      have hsq : 0 ≤ sqTrim d j := by unfold sqTrim; positivity
      linarith only [mul_nonpos_of_nonpos_of_nonneg ha (Nat.cast_nonneg (α:=ℝ) j), mul_nonneg hb hsq]
    refine (exp_le_exp.mpr (hz.trans hM)).trans ?_
    have h := add_one_le_exp (-(1/2:ℝ))
    rw [exp_neg] at h
    have hh := mul_le_mul_of_nonneg_right h (exp_pos (1/2)).le
    rw [inv_mul_cancel₀ (exp_pos _).ne'] at hh
    linarith
  calc
    _ ≤ ∑ j ∈ range n, ((1/2) * ((1/2:ℝ)^j *
        (1+d*valTilt a b j+(1+η)*(d*valTilt a b j)^2/2)) +
        (2*b*d^3)*((1/2:ℝ)^(j+1)*(j:ℝ)^4)) := by
      apply sum_le_sum
      intro j _
      have he0 := expBound he (hun j) ((hun j).trans (show η ≤ 1 by unfold η; linarith))
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp
        (d*valTilt a b j - d*trVal a b d j)) (exp_pos (d*trVal a b d j)).le
      rw [exp_sub, div_mul_cancel₀ _ (exp_pos _).ne'] at h
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (trDelta a hb d j) hd)
        (exp_pos (d*trVal a b d j)).le
      have h2 := mul_le_mul_of_nonneg_right (htr j) (show 0 ≤ b*d^3*(j:ℝ)^4 by positivity)
      have key : exp (d*trVal a b d j) ≤ 1+d*valTilt a b j+(1+η)*(d*valTilt a b j)^2/2 +
          2*b*d^3*(j:ℝ)^4 := by linarith only [h, h1, h2, he0]
      unfold weight
      refine (mul_le_mul_of_nonneg_left key (by positivity : (0:ℝ) ≤ (1/2:ℝ)^(j+1))).trans ?_
      rw [pow_succ]
      exact le_of_eq (by ring)
    _ ≤ 1+(1+η)*d^2*costTilt a b + (2*b*d^3)*75 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, weightedSum, fourSum]
      have r := remainder_nonneg a b d n he
      linarith only [mul_nonneg (show (0:ℝ) ≤ (1/2:ℝ)^n by positivity) r,
        show 0 ≤ (2*b*d^3)*((1/2:ℝ)^n * ((n:ℝ)^4+4*n^3+18*n^2+52*n+75)) by positivity]
    _ ≤ _ := by
      refine le_trans (le_of_eq ?_) (add_one_le_exp _)
      unfold η tune
      ring

lemma weightReady (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 ≤ d → d ≤ δ →
      1/16 ≤ weight a b d 0 ∧ 1/16 ≤ weight a b d 1 ∧
      exp (costTilt a b * d^2 + tune a b * d^3) ≤ 2 ∧ d*(3*b-a) ≤ 1/2 := by
  have hw (j : ℕ) : ContinuousAt (fun t => weight a b t j) (0:ℝ) := by
    unfold weight trVal sqTrim
    fun_prop (disch := norm_num)
  have he : ContinuousAt (fun t : ℝ => exp (costTilt a b * t^2 + tune a b * t^3)) 0 := by fun_prop
  have hd : ContinuousAt (fun t : ℝ => t*(3*b-a)) 0 := by fun_prop
  have hh : ∀ᶠ t : ℝ in 𝓝 0, 1/16 ≤ weight a b t 0 ∧ 1/16 ≤ weight a b t 1 ∧
      exp (costTilt a b * t^2 + tune a b * t^3) ≤ 2 ∧ t*(3*b-a) ≤ 1/2 := by
    filter_upwards [(hw 0).eventually_const_lt (by norm_num [weight] : (1:ℝ)/16 < weight a b 0 0),
      (hw 1).eventually_const_lt (by norm_num [weight] : (1:ℝ)/16 < weight a b 0 1),
      he.eventually_lt_const (by norm_num : exp (costTilt a b * 0^2 + tune a b * 0^3) < 2),
      hd.eventually_lt_const (by norm_num : 0*(3*b-a) < 1/2)] with t h1 h2 h3 h4
    exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  obtain ⟨δ,hδ,hh'⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨δ/2, by positivity, fun d hd hd' => hh' ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hd]
  linarith

end Refined
end ArcCost.Endpoint.MD
end
