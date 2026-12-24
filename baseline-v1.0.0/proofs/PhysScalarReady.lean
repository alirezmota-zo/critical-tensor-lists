import PhysScalarCell
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.PhysScalar
set_option maxHeartbeats 1800000

structure Ready (c D ε z q R H : ℝ) : Prop where
  hq : 0 < q
  hR : 1 ≤ R
  hlog : R = 5*log q
  hH : 1 ≤ H
  hRz : R/q ≤ z
  small : ∀ s : ℝ, 0 ≤ s → s ≤ R/q → mid c s = u+c*(1-2*u)*s
  ht : q⁻¹*H ≤ 1/1000000
  h500 : 500*(q⁻¹*H)^3 ≤ ε/q^2
  hε : 0 < ε
  hεq : ε/q^2 ≤ 1
  hclip : exp 3 ≤ q^3*ε
  box : ∀ S U : ℝ, 0 ≤ S → S ≤ R → 0 ≤ U → U ≤ R → Box c D S U H

lemma logPow (n : ℕ) : Tendsto (fun q : ℝ => (5*log q)^n/q) atTop (𝓝 0) := by
  have t := (isLittleO_log_rpow_rpow_atTop (n:ℝ) (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have l : Tendsto (fun q : ℝ => (log q)^n/q) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using t
  simpa only [mul_pow, mul_div_assoc, mul_zero] using l.const_mul (5^n)

lemma prepare (c D : ℝ) {z ε : ℝ} (hz : 0 < z) (hε : 0 < ε) :
    ∀ᶠ q : ℝ in atTop, ∃ R H : ℝ, Ready c D ε z q R H := by
  obtain ⟨C,n,hC,hb⟩ := localBound c D
  have h1 : Tendsto (fun q : ℝ => (5*log q)/q) atTop (𝓝 0) := by
    simpa using logPow 1
  have h2 : Tendsto (fun q : ℝ => |c*(1-2*u)| *((5*log q)/q)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h1.const_mul |c*(1-2*u)|
  have h3 : Tendsto (fun q : ℝ => C*((5*log q)^n/q)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (logPow n).const_mul C
  have h4 : Tendsto (fun q : ℝ => (500*C^3)*((5*log q)^(n*3)/q)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (logPow (n*3)).const_mul (500*C^3)
  have hu : 0 < u := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (exp 3/ε),
      eventually_ge_atTop ε, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
      h1.eventually (ge_mem_nhds hz), h2.eventually (ge_mem_nhds (half_pos hu)),
      h3.eventually (ge_mem_nhds (show (0:ℝ)<1/1000000 by norm_num)),
      h4.eventually (ge_mem_nhds hε)] with q hq1 hc he hl hrz hmid ht h500
  have hq : 0 < q := by linarith
  have hR : 1 ≤ 5*log q := by linarith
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
    field_simp at h500 ⊢
    linarith only [h500]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have h := (div_le_iff₀ hε).mp hc
    exact h.trans (mul_le_mul_of_nonneg_right
      (show q ≤ q^3 by simpa using pow_le_pow_right₀ hq1 (show 1 ≤ 3 by decide)) hε.le)
  · intro S U hs hs' hU hU'
    exact box_of_bound (hb _ S U hR hs hs' hU hU')

variable {c D ε z q R H : ℝ}

lemma Ready.mass (a : Ready c D ε z q R H) :
    exp (sourceLog c D ε q) ≤ G c D q⁻¹ 0 - G c D q⁻¹ R := by
  have hq := a.hq
  have hr : 0 ≤ R := by linarith [a.hR]
  have h0 := phi_close (a.box 0 0 le_rfl hr le_rfl hr) (inv_nonneg.mpr hq.le) a.hH a.ht
  have h1 := phi_close (a.box R R hr le_rfl hr le_rfl) (inv_nonneg.mpr hq.le) a.hH a.ht
  have i : sourceLog c D ε q + ε/q^2 = -phi c D q⁻¹ 0 := by
    unfold sourceLog phi
    rw [Q_zero]
    unfold P u
    ring
  have sl : (-2:ℝ) ≤ sourceLog c D ε q := by
    linarith only [i,a.hεq,(abs_le.mp h0).2]
  have h2 : G c D q⁻¹ R ≤ exp (-2) * (ε/q^2) := by
    have he : exp R = q^5 := by
      rw [a.hlog, show (5:ℝ)=(↑(5:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hq]
    calc
      G c D q⁻¹ R ≤ exp (1-R) := Real.exp_le_exp.mpr
        (by linarith only [(abs_le.mp h1).1])
      _ = exp (-2)*exp 3/q^5 := by
        rw [exp_sub, he, ← exp_add]; norm_num
      _ ≤ exp (-2)*(ε/q^2) := by
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        field_simp
        linarith only [a.hclip]
  have h3 : G c D q⁻¹ R ≤ exp (sourceLog c D ε q)*(ε/q^2) :=
    h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr sl)
      (div_nonneg a.hε.le (sq_nonneg _)))
  have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε/q^2))
    (exp_pos (sourceLog c D ε q)).le
  rw [← exp_add,i] at h4
  unfold G at *
  linarith only [h3,h4]

end ArcCost.Endpoint.MD.PhysScalar
end

