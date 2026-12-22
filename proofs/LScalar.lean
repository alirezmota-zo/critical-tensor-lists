import PhysMain
/-!
Uniform lower test near the critical list budget. We keep the *exact* cubic
coefficient. The old scalar argument has enough slack to take ε = √q/q.
A second such ε covers the quartic remainder over the logarithmic cutoff.
-/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.CritLow
open PhysScalar
set_option maxHeartbeats 2000000

def slack (q : ℝ) := sqrt q / q

lemma polySmall (C : ℝ) (n : ℕ) :
    ∀ᶠ q : ℝ in atTop, C*(5*log q)^n ≤ sqrt q := by
  have hl : Tendsto (fun q : ℝ => C^2*((5*log q)^(n*2)/q)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (logPow (n*2)).const_mul (C^2)
  filter_upwards [eventually_gt_atTop (0:ℝ),hl.eventually (ge_mem_nhds zero_lt_one)] with q hq h
  rw [← mul_div_assoc,div_le_iff₀ hq,one_mul,pow_mul,←mul_pow] at h
  exact le_of_sq_le_sq (h.trans_eq (sq_sqrt hq.le).symm) (sqrt_nonneg _)

lemma prepareSharp (c D : ℝ) {z : ℝ} (hz : 0 < z) :
    ∀ᶠ q : ℝ in atTop, ∃ R H : ℝ, Ready c D (slack q) z q R H := by
  obtain ⟨C,n,hC,hb⟩ := localBound c D
  have h1 : Tendsto (fun q : ℝ => (5*log q)/q) atTop (𝓝 0) := by
    simpa using logPow 1
  have h2 : Tendsto (fun q : ℝ => |c*(1-2*u)| *((5*log q)/q)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h1.const_mul |c*(1-2*u)|
  have h3 : Tendsto (fun q : ℝ => C*((5*log q)^n/q)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (logPow n).const_mul C
  have hu : 0 < u := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (exp 3),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
      h1.eventually (ge_mem_nhds hz), h2.eventually (ge_mem_nhds (half_pos hu)),
      h3.eventually (ge_mem_nhds (show (0:ℝ)<1/1000000 by norm_num)),
      polySmall (500*C^3) (n*3)] with q hq1 hc hl hrz hmid ht h500
  have hq : 0 < q := by linarith
  have hR : 1 ≤ 5*log q := by linarith
  have hsq := one_le_sqrt.mpr hq1
  have hε : 0 < slack q := by unfold slack; positivity
  refine ⟨5*log q, C*(5*log q)^n, hq,hR,rfl,one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ hR),hrz,?_,?_,?_,hε,?_,?_,?_⟩
  · intro s hs hs'
    have h := (mul_le_mul_of_nonneg_left hs' (abs_nonneg (c*(1-2*u)))).trans hmid
    have h' := neg_le_abs (c*(1-2*u)*s)
    rw [abs_mul, abs_of_nonneg hs] at h'
    exact max_eq_right (show u/2 ≤ u+c*(1-2*u)*s by linarith)
  · refine le_trans (le_of_eq ?_) ht
    ring
  · rw [pow_mul] at h500
    unfold slack
    field_simp
    linarith only [h500]
  · have hs : sqrt q ≤ q := by nlinarith [sq_sqrt hq.le]
    exact (div_le_self hε.le (one_le_pow₀ hq1)).trans ((div_le_one hq).mpr hs)
  · unfold slack
    rw [show q^3*(sqrt q/q) = q^2*sqrt q by field_simp]
    exact hc.trans ((show q ≤ q^2 by nlinarith).trans
      (le_mul_of_one_le_right (sq_nonneg q) hsq))
  · intro S U hs hs' hU hU'
    exact box_of_bound (hb _ S U hR hs hs' hU hU')

/-- The test for the cubic model is valid for the original curve,
with a second slack term, even if it is only controlled near zero. -/
lemma sharpTrial {Z c D z A : ℝ} {h : ℝ → ℝ} (hz : 0 < z) (hzZ : z ≤ Z)
    (hA : 0 ≤ A)
    (hu : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3 + A*s^4) :
    ∀ᶠ q : ℝ in atTop, ∃ F, Trial Z h c D (2*slack q) gam q F := by
  filter_upwards [prepareSharp c D hz,polySmall A 4] with q hq hAq
  obtain ⟨R,H,a⟩ := hq
  rw [←a.hlog] at hAq
  have qp := a.hq
  have he := a.hε
  let f := fun s : ℝ => 2*s+c*s^2+D*s^3
  have T := a.trial (h:=f) hzZ (fun _ _ => le_rfl)
  refine ⟨tail c D q R,qp,T.anti,T.cont,T.zero,?_,?_⟩
  · apply le_trans _ T.source
    apply exp_le_exp.mpr
    unfold sourceLog
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [he]) (sq_nonneg q))
  intro s t hs hst
  rcases le_total R (q*s) with h1|h1
  · have h2 := h1.trans (mul_le_mul_of_nonneg_left hst qp.le)
    unfold tail
    rw [min_eq_right h1,min_eq_right h2,sub_self]
    positivity
  have hsR : s ≤ R/q := (le_div_iff₀ qp).mpr (by rwa [mul_comm])
  have h0 : h s ≤ f s + A*(R/q)^4 :=
    (hu s ⟨hs,hsR.trans a.hRz⟩).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsR 4) hA))
  have h1' : q*(A*(R/q)^4) ≤ slack q/q^2 := by
    unfold slack
    field_simp
    linarith only [hAq]
  apply (T.cell s t hs hst).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  rw [mul_div_assoc (2:ℝ) (slack q)]
  linarith only [mul_le_mul_of_nonneg_left h0 qp.le,h1']

#print axioms sharpTrial
end ArcCost.Endpoint.MD.CritLow
end
