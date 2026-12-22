import PhysScalarReady
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.PhysScalar
set_option maxHeartbeats 1800000

/-- The exponent uses the logarithm of the second-order polynomial ansatz.
This permits an exact squared gap by the exponential tangent inequality. -/
def tail (c D q R s : ℝ) := G c D q⁻¹ (min (q*s) R) - G c D q⁻¹ R

lemma clip_penalty {x y : ℝ} (h : x ≤ y) :
    min 1 (y^2) - min 1 (x^2) ≤ 2*(y-x) := by
  rcases le_total 1 (x^2) with h1|h1
  · rw [min_eq_left h1]
    linarith [min_le_left (1:ℝ) (y^2)]
  rw [min_eq_right h1]
  rcases le_total 1 y with h2|h2
  · nlinarith [min_le_left (1:ℝ) (y^2),sq_nonneg (1-x)]
  · have h3 := mul_le_mul_of_nonneg_right (show y+x ≤ 2 by linarith) (sub_nonneg.mpr h)
    nlinarith [min_le_right (1:ℝ) (y^2)]

lemma penalty_incr {q s t t' : ℝ} (c l ε : ℝ) (hq : 0 < q) (h : t' ≤ t) :
    q*(t'-l)+ε/q^2 - gam*penalty c q s t' ≤
    q*(t-l)+ε/q^2 - gam*penalty c q s t := by
  have h0 := mul_le_mul_of_nonneg_left h hq.le
  have h1 := clip_penalty (show q*(t'-s)-mid c s-bias c/q ≤
    q*(t-s)-mid c s-bias c/q by linarith)
  unfold penalty gam
  linarith only [h0,h1]

variable {c D ε z q R H : ℝ} {h : ℝ → ℝ}

lemma Ready.cell_raw (a : Ready c D ε z q R H)
    (hu : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : q*t ≤ R) :
    tail c D q R s - tail c D q R t ≤
      (1/4)*exp (q*(t-h s)+ε/q^2 - gam*penalty c q s t) := by
  have hq := a.hq
  have hqs := mul_nonneg hq.le hs
  have hqt := mul_nonneg hq.le (hs.trans hst)
  have hsR := (mul_le_mul_of_nonneg_left hst hq.le).trans ht
  have hsz : s ≤ R/q := (le_div_iff₀ hq).mpr (by rwa [mul_comm])
  have b := a.box _ _ hqs hsR hqt ht
  have hp : penalty c q s t = min 1 ((w c q⁻¹ (q*s) (q*t))^2) := by
    unfold penalty
    rw [a.small s hs hsz]
    unfold w k p bias u
    congr 2
    field_simp
    ring
  have hl : q*t-2*(q*s)-q⁻¹*c*(q*s)^2-(q⁻¹)^2*D*(q*s)^3 ≤ q*(t-h s) := by
    have h0 := mul_le_mul_of_nonneg_left (hu s ⟨hs,hsz.trans a.hRz⟩) hq.le
    calc
      _ = q*(t-(2*s+c*s^2+D*s^3)) := by field_simp; ring
      _ ≤ _ := by linarith only [h0]
  have hb := box_gap b (inv_nonneg.mpr hq.le) a.hH a.ht
  have h1 := exp_gap (phi c D q⁻¹ (q*s)) (phi c D q⁻¹ (q*t))
  rw [phi_identity] at h1
  have h2 : 4*(G c D q⁻¹ (q*s)-G c D q⁻¹ (q*t)) ≤
      exp (q*(t-h s)+ε/q^2 - gam*penalty c q s t) := by
    rw [hp]
    exact h1.trans (Real.exp_le_exp.mpr (by linarith only [hb,hl,a.h500]))
  unfold tail
  rw [min_eq_left hsR,min_eq_left ht]
  linarith only [h2]

lemma Ready.cell (a : Ready c D ε z q R H)
    (hu : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    tail c D q R s - tail c D q R t ≤
      (1/4)*exp (q*(t-h s)+ε/q^2 - gam*penalty c q s t) := by
  have hq := a.hq
  rcases le_total R (q*s) with h1|h1
  · have h2 := h1.trans (mul_le_mul_of_nonneg_left hst hq.le)
    unfold tail
    rw [min_eq_right h1,min_eq_right h2,sub_self]
    positivity
  rcases le_total (q*t) R with h2|h2
  · exact a.cell_raw hu hs hst h2
  have ht : R/q ≤ t := (div_le_iff₀ hq).mpr (by rwa [mul_comm])
  have hl : s ≤ R/q := (le_div_iff₀ hq).mpr (by rwa [mul_comm])
  have hd : q*(R/q) = R := by field_simp
  have eq : tail c D q R t = tail c D q R (R/q) := by
    unfold tail; rw [min_eq_right h2,hd,min_self]
  rw [eq]
  exact (a.cell_raw hu hs hl hd.le).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (penalty_incr c (h s) ε hq ht)) (by norm_num))

lemma Ready.trial {Z : ℝ} (a : Ready c D ε z q R H) (hzZ : z ≤ Z)
    (hu : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3) :
    Trial Z h c D ε gam q (tail c D q R) := by
  have hq := a.hq
  have hr : 0 ≤ R := by linarith [a.hR]
  refine ⟨hq,?_,?_,?_,?_,a.cell hu⟩
  · intro s hs t ht hst
    have h0 := le_min (mul_nonneg hq.le (show 0 ≤ s from hs)) hr
    have h1 := le_min (mul_nonneg hq.le (show 0 ≤ t from ht)) hr
    have hb := a.box _ _ h0 (min_le_right _ _) h1 (min_le_right _ _)
    exact sub_le_sub (G_anti hb (inv_nonneg.mpr hq.le) a.hH a.ht
      (min_le_min_right _ (mul_le_mul_of_nonneg_left hst hq.le))) le_rfl
  · apply Continuous.continuousOn
    unfold tail G phi P Q
    fun_prop
  · have l : R ≤ q*Z := by
      rw [mul_comm]
      exact (div_le_iff₀ hq).mp (a.hRz.trans hzZ)
    unfold tail; rw [min_eq_right l,sub_self]
  · unfold tail
    rw [mul_zero,min_eq_left hr]
    exact a.mass

end ArcCost.Endpoint.MD.PhysScalar

namespace ArcCost.Endpoint.MD
open PhysScalar

/-- Shifted scalar certificate on all nonnegative intervals. Positivity of the two
coefficients is included for compatibility, though the construction itself works
for arbitrary real coefficients of the local cubic upper bound. -/
theorem scalar {Z c D z : ℝ} {h : ℝ → ℝ} (_hc : 0 < c) (_hD : 0 < D) (hz : 0 < z)
    (hzZ : z ≤ Z) (hu : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3)
    {ε : ℝ} (he : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ q : ℝ in atTop, ∃ F : ℝ → ℝ, Trial Z h c D ε γ q F := by
  refine ⟨gam,by unfold gam; norm_num,?_⟩
  filter_upwards [prepare c D hz he] with q hq
  obtain ⟨R,H,a⟩ := hq
  exact ⟨tail c D q R,a.trial hzZ hu⟩

#print axioms scalar
end ArcCost.Endpoint.MD
end

