import CrossRegimes

/-!
Second-order expansion of the physical arc and its slope-two specialization.
The identity giving the remainder is exact on the closed arc, including zero.
-/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.Physical
set_option maxHeartbeats 1200000
variable (p : Physical)

def coeff6 (s : ℝ) : ℝ := ((p.secant s)^2+(p.ξ/p.ζ)^2)/(2*p.ξ*p.P)

def c6 : ℝ := (4+(p.ξ/p.ζ)^2)/(2*p.ξ*p.P)

lemma c6_pos : 0 < p.c6 := by
  have := p.hξ
  have := p.P_pos
  unfold c6
  positivity

lemma coeff6_cont : ContinuousAt p.coeff6 0 := by
  unfold coeff6
  exact ((p.secant_cont.pow 2).add continuousAt_const).div_const _

lemma coeff6_zero (hk : p.κ = 2) : p.coeff6 0 = p.c6 := by
  rw [coeff6,p.secant_zero,hk,c6]
  norm_num

theorem curvature6 {s : ℝ} (hs : s ∈ Set.Icc 0 p.Z) :
    2*p.ξ*p.P*(p.h s-p.κ*s) = (p.h s)^2+(p.ξ/p.ζ)^2*s^2 := by
  have circle := (p.onArc hs).2.2
  unfold y at circle
  have hp := p.P_pos
  have hz := p.hζ
  have lin : 2*p.ξ*p.P*(p.κ*s) = p.ξ^2*(2*p.d*(s/p.ζ)) := by
    unfold κ
    field_simp
  rw [mul_sub,lin,h,ite_eq_left hs.2]
  calc
    _ = p.ξ^2*((p.P-p.g s)^2+(s/p.ζ)^2) := by
      linarith only [congrArg (fun x : ℝ => p.ξ^2*x) circle]
    _ = _ := by ring

theorem expansion6 {s : ℝ} (hs : s ∈ Set.Icc 0 p.Z) :
    p.h s = p.κ*s+p.coeff6 s*s^2 := by
  have v := p.curvature6 hs
  rw [p.secant_identity hs] at v
  rw [p.secant_identity hs,coeff6]
  have := p.hξ
  have := p.P_pos
  rw [div_pow] at v
  field_simp
  linarith only [v]

theorem c6_lower (hk : p.κ = 2) :
    ∀ s ∈ Set.Icc 0 p.Z, 2*s+p.c6*s^2 ≤ p.h s := by
  intro s hs
  have v := p.curvature6 hs
  have u := p.support hs.1
  rw [hk] at u v
  have sq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs.1) u 2
  have := p.hξ
  have := p.P_pos
  unfold c6
  rw [div_pow] at v
  field_simp
  linarith only [v,sq]

theorem c6_upper (hk : p.κ = 2) {C : ℝ} (hc : p.c6 < C) :
    ∃ z : ℝ, 0 < z ∧ ∀ s ∈ Set.Icc 0 z, p.h s ≤ 2*s+C*s^2 := by
  have h0 : p.coeff6 0 < C := by rw [p.coeff6_zero hk]; exact hc
  obtain ⟨r,hr,hbound⟩ := Metric.eventually_nhds_iff.mp
    (p.coeff6_cont.eventually (gt_mem_nhds h0))
  refine ⟨min p.Z (r/2),lt_min p.Z_pos (by positivity),?_⟩
  intro s hs
  obtain ⟨hz,hu⟩ := le_min_iff.mp hs.2
  have hd : dist s 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    linarith
  have cmp : p.coeff6 s < C := hbound hd
  rw [p.expansion6 ⟨hs.1,hz⟩,hk]
  exact add_le_add_right (mul_le_mul_of_nonneg_right cmp.le (sq_nonneg s)) _

/-- The one-sided quadratic coefficient, for arbitrary physical slope. -/
theorem limit6 :
    Tendsto (fun s => (p.h s-p.κ*s)/s^2) (𝓝[>] (0:ℝ))
      (𝓝 (((p.κ)^2+(p.ξ/p.ζ)^2)/(2*p.ξ*p.P))) := by
  have lim : Tendsto p.coeff6 (𝓝[>] (0:ℝ)) (𝓝 (p.coeff6 0)) :=
    p.coeff6_cont.tendsto.mono_left nhdsWithin_le_nhds
  rw [show p.coeff6 0 = _ from (by rw [coeff6,p.secant_zero] :
    p.coeff6 0 = ((p.κ)^2+(p.ξ/p.ζ)^2)/(2*p.ξ*p.P))] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds p.Z_pos)] with s hs hu
  change 0 < s at hs
  change s < p.Z at hu
  rw [p.expansion6 ⟨hs.le,hu.le⟩,add_sub_cancel_left,mul_div_cancel_right₀ _
    (pow_ne_zero _ hs.ne')]

#print axioms limit6
#print axioms c6_pos
#print axioms coeff6_cont
#print axioms coeff6_zero
#print axioms curvature6
#print axioms expansion6
#print axioms c6_lower
#print axioms c6_upper
end ArcCost.Endpoint.Physical

namespace IndependentR4

/-- R5's examplePrice represents demands (3,4), prices (14,1), P=7 and d=1. -/
theorem c6_34 : examplePrice.c6 = 50/49 := by
  norm_num [ArcCost.Endpoint.Physical.c6,examplePrice]

theorem constant6_34 :
    1 / (16*3*examplePrice.c6*(log 2)^2) = 49/(2400*(log 2)^2) := by
  rw [c6_34]
  have h : 0 < log 2 := log_pos (by norm_num)
  field_simp
  norm_num

#print axioms c6_34
#print axioms constant6_34
end IndependentR4
end
