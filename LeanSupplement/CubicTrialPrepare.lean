import CubicTrialCore
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.PhysScalar
set_option maxHeartbeats 2000000

lemma powerShiftChoice (N : ℕ) : ∃ M : ℝ, 3 ≤ M ∧ (1+2/M)^N ≤ 17/16 := by
  have hi : Tendsto (fun M : ℝ => 2/M) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul (2:ℝ)
  have h : Tendsto (fun M : ℝ => (1+2/M)^N) atTop (𝓝 1) := by
    simpa only [add_zero,one_pow] using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).add hi).pow N
  obtain ⟨M,hm⟩ := eventually_atTop.mp ((eventually_ge_atTop (3:ℝ)).and
    (h.eventually (ge_mem_nhds (by norm_num : (1:ℝ)<17/16))))
  exact ⟨M,(hm M le_rfl).1,(hm M le_rfl).2⟩

lemma powerGrow {N : ℕ} {M C S U : ℝ} (hM : 3 ≤ M) (hC : 0 ≤ C)
    (hpow : (1+2/M)^N ≤ 17/16) (hs : 0 ≤ S) (hSU : S ≤ U) (hUS : U ≤ S+2) :
    C*(U+M)^N ≤ 17/16*(C*(S+M)^N) := by
  have hm : 0 < M := by linarith
  have hsm : 0 < S+M := by linarith
  have hum : 0 ≤ U+M := by linarith
  have hratio : (U+M)/(S+M) ≤ 1+2/M := by
    calc
      _ ≤ (S+2+M)/(S+M) := div_le_div_of_nonneg_right (by linarith) hsm.le
      _ = 1+2/(S+M) := by field_simp; ring
      _ ≤ _ := by linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hm (show M ≤ S+M by linarith)]
  have hh := (pow_le_pow_left₀ (div_nonneg hum hsm.le) hratio N).trans hpow
  rw [div_pow] at hh
  have h' := (div_le_iff₀ (pow_pos hsm N)).mp hh
  linarith only [mul_le_mul_of_nonneg_left h' hC]

theorem preparePower (c D : ℝ) {A z : ℝ} (hz : 0 < z) (hA : 0 ≤ A) :
    ∃ T : ℝ → ℝ, ∀ᶠ q : ℝ in atTop, ∃ R H : ℝ, PowerReady T c D A z q R H := by
  obtain ⟨C,n,hC,hb⟩ := localBound c D
  let N := n*3+4
  obtain ⟨M,hM,hpow⟩ := powerShiftChoice N
  let C' := 1000*C^3+2*A+1
  let T := fun S : ℝ => C'*(S+M)^N
  have hCp : 0 < C' := by unfold C'; positivity
  have hM0 : 0 < M := by linarith
  have hg : 0 < gam/24576 := by unfold gam; norm_num
  have htend (C₀ : ℝ) (k : ℕ) : Tendsto (fun q : ℝ => C₀*((5*log q)^k/q)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (logPow k).const_mul C₀
  have hqsmall : ∀ᶠ q : ℝ in atTop, 1/q^2 ≤ gam/24576 := by
    have hlim : Tendsto (fun q : ℝ => 1/q^2) atTop (𝓝 0) := by
      simpa [one_div,inv_pow] using (tendsto_inv_atTop_zero : Tendsto (fun q : ℝ => q⁻¹) atTop (𝓝 0)).pow 2
    exact hlim.eventually (ge_mem_nhds hg)
  refine ⟨T,?_⟩
  filter_upwards [prepare c D hz (show (0:ℝ)<1 by norm_num),eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (exp 2),eventually_ge_atTop (T 0+1),hqsmall,
    (htend (C*4^n) n).eventually (ge_mem_nhds (show (0:ℝ)<1/1000000 by norm_num)),
    (htend (5*C'*(1+M)^N) N).eventually (ge_mem_nhds hg),
    (htend A 4).eventually (ge_mem_nhds hg)] with q hq1 hq2 hq3 hq4 hqs hlocal hfarT hfarA
  obtain ⟨R,H,a⟩ := hq1
  rw [← a.hlog] at hlocal hfarT hfarA
  have hq := a.hq
  have hR : 1 ≤ R := a.hR
  have hR0 : 0 ≤ R := by linarith
  refine ⟨R,H,⟨a,?_,?_,?_,?_,?_,?_,?_,hq3,hA⟩⟩
  · intro S hs
    unfold T
    positivity
  · intro S hs U hu hSU
    have h : S+M ≤ U+M := by linarith only [hSU]
    have h0 : 0 ≤ S+M := by linarith only [show 0 ≤ S from hs,hM]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h N) hCp.le
  · unfold T
    fun_prop
  · intro S U hs hSU hUS
    exact powerGrow hM hCp.le hpow hs hSU hUS
  · intro S U hs hSU hUR hUS
    let H' := C*(S+3)^n
    have hS : S ≤ R := hSU.trans hUR
    have hB : 1 ≤ S+3 := by linarith
    have hHp : 1 ≤ H' := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hB)
    have h4 : S+3 ≤ 4*R := by linarith
    have hh : q⁻¹*H' ≤ 1/1000000 := by
      have hbnd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ S+3) h4 n)
        (show 0 ≤ C by linarith)
      rw [mul_pow] at hbnd
      have hh := mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr hq.le)
      unfold H' at *
      rw [div_eq_mul_inv] at hlocal
      linarith only [hh,hlocal]
    have b' := box_of_bound (hb (S+3) S U hB hs (by linarith) (hs.trans hSU) (by linarith))
    refine ⟨H',hHp,hh,b',?_⟩
    have hSM : 1 ≤ S+M := by linarith
    have hpow1 : (S+3)^(3*n) ≤ (S+M)^N := calc
      _ ≤ (S+M)^(3*n) := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ hSM (by unfold N; omega)
    have hpow2 : S^4 ≤ (S+M)^N := calc
      _ ≤ (S+M)^4 := pow_le_pow_left₀ hs (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ hSM (by unfold N; omega)
    unfold H' T C'
    rw [mul_pow,← pow_mul,show n*3=3*n by omega]
    linarith only [mul_le_mul_of_nonneg_left hpow1 (show 0 ≤ C^3 by positivity),
      mul_le_mul_of_nonneg_left hpow2 hA,show 0 ≤ (S+M)^N by positivity]
  · have h0 := a.h500.trans hqs
    have hratio : q⁻¹^3 ≤ q⁻¹ := by
      field_simp
      nlinarith only [sq_nonneg (q-1),hq2]
    have hRm : R+M ≤ (1+M)*R := by
      nlinarith only [mul_nonneg hM0.le (sub_nonneg.mpr hR)]
    have htR : T R ≤ C'*(1+M)^N*R^N := by
      unfold T
      rw [mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRm N) hCp.le
    have h1 := mul_le_mul hratio htR (show 0 ≤ T R by unfold T; positivity)
      (show 0 ≤ q⁻¹ by positivity)
    have h2 := mul_le_mul_of_nonneg_right hratio (show 0 ≤ A*R^4 by positivity)
    rw [div_eq_mul_inv] at hfarT hfarA
    linarith only [h0,h1,h2,hfarT,hfarA,show gam/8192=3*(gam/24576) by ring]
  · have hp : 0 ≤ T 0+1 := by unfold T; positivity
    have h := mul_le_mul_of_nonneg_left hq4 (show 0 ≤ q⁻¹^3 by positivity)
    have h2 : q⁻¹^3*q ≤ 1 := by
      field_simp
      nlinarith only [sq_nonneg (q-1),hq2]
    exact h.trans h2

#print axioms preparePower
end ArcCost.Endpoint.MD.PhysScalar
end
