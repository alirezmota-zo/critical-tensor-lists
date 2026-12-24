import CubicTrialCore
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.PhysScalar
set_option maxHeartbeats 2000000
variable {T : ℝ → ℝ} {c D A z q R H : ℝ} {h : ℝ → ℝ}

lemma powerPenalty_incr {q s t t' : ℝ} (c l : ℝ) (hq : 0 < q) (h : t' ≤ t) :
    q*(t'-l) - (gam/2)*penalty c q s t' ≤
    q*(t-l) - (gam/2)*penalty c q s t := by
  have h0 := mul_le_mul_of_nonneg_left h hq.le
  have h1 := clip_penalty (show q*(t'-s)-mid c s-bias c/q ≤
    q*(t-s)-mid c s-bias c/q by linarith)
  unfold penalty gam
  linarith only [h0,h1]

lemma PowerReady.mass (a : PowerReady T c D A z q R H) :
    exp (sourceLog c D ((T 0+1)/q) q) ≤ powerG T c D q⁻¹ 0-powerG T c D q⁻¹ R := by
  have hq := a.old.hq
  have hr : 0 ≤ R := by linarith [a.old.hR]
  have h0 := phi_close (a.old.box 0 0 le_rfl hr le_rfl hr) (inv_nonneg.mpr hq.le) a.old.hH a.old.ht
  have h1 := phi_close (a.old.box R R hr le_rfl hr le_rfl) (inv_nonneg.mpr hq.le) a.old.hH a.old.ht
  have i : sourceLog c D ((T 0+1)/q) q + q⁻¹^3 = -powerPhi T c D q⁻¹ 0 := by
    unfold sourceLog powerPhi phi
    rw [Q_zero]
    unfold P u
    field_simp
    ring
  have i' : sourceLog c D ((T 0+1)/q) q = -phi c D q⁻¹ 0 - q⁻¹^3*(T 0+1) := by
    unfold powerPhi at i
    linarith only [i]
  have sl : (-2:ℝ) ≤ sourceLog c D ((T 0+1)/q) q := by
    linarith only [i',a.massSmall,(abs_le.mp h0).2]
  have h2 : powerG T c D q⁻¹ R ≤ exp (-2) * q⁻¹^3 := by
    have he : exp R = q^5 := by
      rw [a.old.hlog, show (5:ℝ)=(↑(5:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hq]
    have hT := mul_nonneg (pow_nonneg (inv_nonneg.mpr hq.le) 3) (a.Tnonneg R hr)
    have hh : exp 3 ≤ q^2 := by
      have h := pow_le_pow_left₀ (exp_pos (2:ℝ)).le a.qLarge 2
      rw [← exp_nsmul] at h
      exact (exp_le_exp.mpr (by norm_num : (3:ℝ) ≤ 2 • (2:ℝ))).trans h
    calc
      powerG T c D q⁻¹ R ≤ exp (1-R) := Real.exp_le_exp.mpr
        (by unfold powerPhi; linarith only [(abs_le.mp h1).1,hT])
      _ = exp (-2)*exp 3/q^5 := by
        rw [exp_sub, he, ← exp_add]; norm_num
      _ ≤ exp (-2)*q⁻¹^3 := by
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        field_simp
        linarith only [hh]
  have h3 : powerG T c D q⁻¹ R ≤ exp (sourceLog c D ((T 0+1)/q) q)*q⁻¹^3 :=
    h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr sl) (by positivity))
  have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (q⁻¹^3))
    (exp_pos (sourceLog c D ((T 0+1)/q) q)).le
  rw [← exp_add,i] at h4
  unfold powerG at *
  linarith only [h3,h4]

lemma PowerReady.cell_raw (a : PowerReady T c D A z q R H)
    (hu : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3+A*s^4)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : q*t ≤ R) :
    powerTail T c D q R s-powerTail T c D q R t ≤
      (1/4)*exp (q*(t-h s) - (gam/2)*penalty c q s t) := by
  have hq := a.old.hq
  have hqs := mul_nonneg hq.le hs
  have hsR := (mul_le_mul_of_nonneg_left hst hq.le).trans ht
  have hsz : s ≤ R/q := (le_div_iff₀ hq).mpr (by rwa [mul_comm])
  have hp : penalty c q s t = min 1 ((w c q⁻¹ (q*s) (q*t))^2) := by
    unfold penalty
    rw [a.old.small s hs hsz]
    unfold w k p bias u
    congr 2
    field_simp
    ring
  have hl : q*t-2*(q*s)-q⁻¹*c*(q*s)^2-(q⁻¹)^2*D*(q*s)^3-(A*q⁻¹^3*(q*s)^4) ≤ q*(t-h s) := by
    have h0 := mul_le_mul_of_nonneg_left (hu s ⟨hs,hsz.trans a.old.hRz⟩) hq.le
    calc
      _ = q*(t-(2*s+c*s^2+D*s^3+A*s^4)) := by field_simp; ring
      _ ≤ _ := by linarith only [h0]
  have hb := a.gap hqs (mul_le_mul_of_nonneg_left hst hq.le) ht
  have h1 := exp_gap (powerPhi T c D q⁻¹ (q*s)) (powerPhi T c D q⁻¹ (q*t))
  have h2 : 4*(powerG T c D q⁻¹ (q*s)-powerG T c D q⁻¹ (q*t)) ≤
      exp (q*(t-h s) - (gam/2)*penalty c q s t) := by
    rw [hp]
    apply h1.trans (Real.exp_le_exp.mpr ?_)
    have hid := phi_identity c D q⁻¹ (q*s) (q*t)
    unfold baseE at hb
    unfold powerPhi at hb ⊢
    nlinarith only [hb,hl,hid]
  unfold powerTail
  rw [min_eq_left hsR,min_eq_left ht]
  linarith only [h2]

lemma PowerReady.cell (a : PowerReady T c D A z q R H)
    (hu : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3+A*s^4)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    powerTail T c D q R s-powerTail T c D q R t ≤
      (1/4)*exp (q*(t-h s) - (gam/2)*penalty c q s t) := by
  have hq := a.old.hq
  rcases le_total R (q*s) with h1|h1
  · have h2 := h1.trans (mul_le_mul_of_nonneg_left hst hq.le)
    unfold powerTail
    rw [min_eq_right h1,min_eq_right h2,sub_self]
    positivity
  rcases le_total (q*t) R with h2|h2
  · exact a.cell_raw hu hs hst h2
  have ht : R/q ≤ t := (div_le_iff₀ hq).mpr (by rwa [mul_comm])
  have hl : s ≤ R/q := (le_div_iff₀ hq).mpr (by rwa [mul_comm])
  have hd : q*(R/q)=R := by field_simp
  have eq : powerTail T c D q R t=powerTail T c D q R (R/q) := by
    unfold powerTail; rw [min_eq_right h2,hd,min_self]
  rw [eq]
  exact (a.cell_raw hu hs hl hd.le).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (powerPenalty_incr c (h s) hq ht)) (by norm_num))

lemma PowerReady.trial {Z : ℝ} (a : PowerReady T c D A z q R H) (hzZ : z ≤ Z)
    (hu : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3+A*s^4) :
    Trial Z h c D ((T 0+1)/q) (gam/2) q (powerTail T c D q R) := by
  have hq := a.old.hq
  have hr : 0 ≤ R := by linarith [a.old.hR]
  refine ⟨hq,?_,?_,?_,?_,?_⟩
  · intro s hs t ht hst
    have h0 := le_min (mul_nonneg hq.le (show 0 ≤ s from hs)) hr
    have h1 := le_min (mul_nonneg hq.le (show 0 ≤ t from ht)) hr
    have hb := a.old.box _ _ h0 (min_le_right _ _) h1 (min_le_right _ _)
    have hm := min_le_min_right R (mul_le_mul_of_nonneg_left hst hq.le)
    exact sub_le_sub (powerG_anti hb (inv_nonneg.mpr hq.le) a.old.hH a.old.ht hm
      (a.Tmono h0 h1 hm)) le_rfl
  · apply Continuous.continuousOn
    have := a.Tcont
    unfold powerTail powerG powerPhi phi P Q
    fun_prop
  · have l : R ≤ q*Z := by
      rw [mul_comm]
      exact (div_le_iff₀ hq).mp (a.old.hRz.trans hzZ)
    unfold powerTail; rw [min_eq_right l,sub_self]
  · unfold powerTail
    rw [mul_zero,min_eq_left hr]
    exact a.mass
  · intro s t hs hst
    apply (a.cell hu s t hs hst).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    have hh : 0 ≤ ((T 0+1)/q)/q^2 := by
      have := a.Tnonneg 0 le_rfl
      positivity
    linarith only [hh]

#print axioms PowerReady.mass
#print axioms PowerReady.trial
end ArcCost.Endpoint.MD.PhysScalar
end
