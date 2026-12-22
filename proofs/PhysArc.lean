import PhysPrice

/-!
Third-order curvature of circular physical arcs at slope two.
The coefficient multiplying the cube is continuous at the endpoint. The
global lower bound follows separately from the closed-arc identity.
-/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 1800000

def physicalD (p : Physical) := 2*p.c6/(p.ξ*p.P)

lemma physicalD_pos (p : Physical) : 0 < physicalD p :=
  div_pos (mul_pos (by norm_num) p.c6_pos) (mul_pos p.hξ p.P_pos)

lemma physicalD_eq (p : Physical) : 2*p.ξ*p.P * physicalD p = 4*p.c6 := by
  have hi := p.hξ
  have hp := p.P_pos
  unfold physicalD
  field_simp
  ring

lemma physicalD_ratio (p : Physical) (hk : p.κ = 2) :
    physicalD p / p.c6^2 = p.d^2/(p.P^2+p.d^2) := by
  have hi := p.hξ
  have hp := p.P_pos
  have hz := p.hζ
  have hc := p.c6_pos
  have h : p.ξ/p.ζ*p.d = 2*p.P := by
    unfold Physical.κ at hk
    field_simp at hk ⊢
    linarith only [hk]
  have h' : (p.ξ/p.ζ)^2*p.d^2 = 4*p.P^2 := by
    rw [←mul_pow,h]; ring
  have e : 2*p.ξ*p.P*p.c6=4+(p.ξ/p.ζ)^2 := mul_div_cancel₀ _ (by positivity)
  have e' : 2*p.ξ*p.P*p.c6*p.d^2 = 4*(p.P^2+p.d^2) := by
    rw [e]; linarith only [h']
  rw [div_eq_div_iff (by positivity) (by positivity)]
  apply mul_left_cancel₀ (show 2*p.ξ*p.P ≠ 0 by positivity)
  linear_combination (p.P^2+p.d^2)*physicalD_eq p - p.c6*e'

lemma physicalD_lt (p : Physical) (hk : p.κ = 2) :
    physicalD p < p.c6^2/2 := by
  have hp := p.P_pos
  have hc := p.c6_pos
  have l : physicalD p / p.c6^2 < 1/2 := by
    rw [physicalD_ratio p hk, div_lt_iff₀ (by positivity)]
    linarith only [pow_lt_pow_left₀ p.hdP p.hd.le (show 2 ≠ (0:ℕ) by decide)]
  linarith only [(div_lt_iff₀ (by positivity : 0 < p.c6^2)).mp l]

def arcThird (p : Physical) (s : ℝ) :=
  (4*p.coeff6 s+(p.coeff6 s)^2*s)/(2*p.ξ*p.P)

lemma arcThird_zero (p : Physical) (hk : p.κ = 2) : arcThird p 0 = physicalD p := by
  unfold arcThird
  rw [p.coeff6_zero hk, mul_zero, add_zero]
  exact (div_eq_iff (by have := p.hξ; have := p.P_pos; positivity)).mpr
    (by rw [mul_comm (physicalD p),physicalD_eq])

lemma arcThird_cont (p : Physical) : ContinuousAt (arcThird p) 0 := by
  unfold arcThird
  exact ((continuousAt_const.mul p.coeff6_cont).add
    ((p.coeff6_cont.pow 2).mul continuousAt_id)).div_const _

lemma arcThird_expansion (p : Physical) (hk : p.κ = 2) {s : ℝ}
    (hs : s ∈ Set.Icc 0 p.Z) :
    p.h s = 2*s+p.c6*s^2+arcThird p s*s^3 := by
  have hp := p.P_pos
  have hi := p.hξ
  have hcur := p.curvature6 hs
  have h := p.expansion6 hs
  rw [hk] at hcur h
  have sq : (p.h s)^2 = (2*s+p.coeff6 s*s^2)^2 := congrArg (fun x : ℝ => x^2) h
  have ec : 2*p.ξ*p.P*p.c6=4+(p.ξ/p.ζ)^2 := mul_div_cancel₀ _ (by positivity)
  have ed : 2*p.ξ*p.P*arcThird p s=4*p.coeff6 s+(p.coeff6 s)^2*s :=
    mul_div_cancel₀ _ (by positivity)
  apply mul_left_cancel₀ (show 2*p.ξ*p.P ≠ 0 by positivity)
  linear_combination hcur + sq - s^2*ec - s^3*ed

theorem arcThird_limit (p : Physical) (hk : p.κ = 2) :
    Tendsto (fun s => (p.h s-(2*s+p.c6*s^2))/s^3) (𝓝[>] (0:ℝ))
      (𝓝 (physicalD p)) := by
  have lim : Tendsto (arcThird p) (𝓝[>] (0:ℝ)) (𝓝 (arcThird p 0)) :=
    (arcThird_cont p).tendsto.mono_left nhdsWithin_le_nhds
  rw [arcThird_zero p hk] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds p.Z_pos)] with s hs hu
  change 0 < s at hs
  change s < p.Z at hu
  rw [arcThird_expansion p hk ⟨hs.le,hu.le⟩,add_sub_cancel_left,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hs.ne')]

lemma arcThird_lower (p : Physical) (hk : p.κ = 2) (s : ℝ) (hs : 0 ≤ s) (hsZ : s ≤ p.Z) :
    2*s+p.c6*s^2+physicalD p*s^3 ≤ p.h s := by
  have hp := p.P_pos
  have hi := p.hξ
  have hc := p.c6_pos
  have hcur := p.curvature6 ⟨hs,hsZ⟩
  rw [hk] at hcur
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2*s+p.c6*s^2)
    (p.c6_lower hk s ⟨hs,hsZ⟩) 2
  have ec : 2*p.ξ*p.P*p.c6=4+(p.ξ/p.ζ)^2 := mul_div_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*p.ξ*p.P by positivity)
  have e2 := congrArg (fun x : ℝ => x*s^2) ec
  have e3 := congrArg (fun x : ℝ => x*s^3) (physicalD_eq p)
  linarith only [e2,e3,hcur,hsq,sq_nonneg (p.c6*s^2)]

lemma arcThird_upper (p : Physical) (hk : p.κ = 2) (D : ℝ) (hD : physicalD p < D) :
    ∃ z : ℝ, 0 < z ∧ z ≤ p.Z ∧ ∀ s ∈ Set.Icc 0 z, p.h s ≤ 2*s+p.c6*s^2+D*s^3 := by
  have h0 : arcThird p 0 < D := (arcThird_zero p hk).trans_lt hD
  obtain ⟨r,hr,hbound⟩ := Metric.eventually_nhds_iff.mp
    ((arcThird_cont p).eventually (gt_mem_nhds h0))
  refine ⟨min p.Z (r/2),lt_min p.Z_pos (by positivity),min_le_left _ _,?_⟩
  intro s hs
  obtain ⟨hz,hu⟩ := le_min_iff.mp hs.2
  have hd : dist s 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    linarith
  have cmp : arcThird p s < D := hbound hd
  rw [arcThird_expansion p hk ⟨hs.1,hz⟩]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right cmp.le (pow_nonneg hs.1 _))

theorem arcData (p : Physical) (hk : p.κ = 2) :
    0 < physicalD p ∧ physicalD p < p.c6^2/2 ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ p.Z → 2*s+p.c6*s^2+physicalD p*s^3 ≤ p.h s) ∧
    (∀ D : ℝ, physicalD p < D → ∃ z : ℝ, 0 < z ∧ z ≤ p.Z ∧
      ∀ s ∈ Set.Icc 0 z, p.h s ≤ 2*s+p.c6*s^2+D*s^3) :=
  ⟨physicalD_pos p,physicalD_lt p hk,arcThird_lower p hk,arcThird_upper p hk⟩

theorem params {c D : ℝ} (hc : 0 < c) (hD : D ≤ c^2/2) :
    0 < qa c ∧ qa c < c/2 ∧ 0 < cubic c D ∧ 0 < coeff c D := by
  have hu : 0 < 2*log 2 := by positivity
  have h₁ : 1/2 < 1/(2*log 2) := (lt_div_iff₀ hu).mpr (by linarith only [log_two_lt_d9])
  have h₂ : 1/(2*log 2) < 3/4 := (div_lt_iff₀ hu).mpr (by linarith only [log_two_gt_d9])
  have q₁ : c/4 < qa c := by
    unfold qa; linarith only [mul_lt_mul_of_pos_left h₂ hc]
  have q₂ : qa c < c/2 := by
    unfold qa; linarith only [mul_lt_mul_of_pos_left h₁ hc]
  refine ⟨lt_trans (by positivity) q₁,q₂,?_,?_⟩
  · unfold cubic
    linarith only [mul_lt_mul_of_pos_right q₁ hc,hD]
  · unfold coeff
    apply div_pos _ (by norm_num)
    apply sub_pos.mpr
    rw [div_lt_iff₀ hc]
    have g : 0 < (38*log 2-11)-13*log 2/2 := by linarith only [log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left hD (show 0 ≤ 13*log 2 by positivity),
      mul_pos g (sq_pos_of_pos hc)]

open IndependentR4

theorem physicalD34 : physicalD examplePrice = 50/2401 := by
  rw [physicalD,c6_34]
  norm_num [examplePrice]

theorem ratio34 : physicalD examplePrice / examplePrice.c6^2 = 1/50 := by
  rw [physicalD34,c6_34]
  norm_num

theorem coeff34 : coeff examplePrice.c6 (physicalD examplePrice) = (1887*log 2-550)/147 := by
  rw [physicalD34,c6_34,coeff]
  ring

theorem coeff34_pos : 0 < (1887*log 2-550)/147 := by
  rw [←coeff34]
  exact (params examplePrice.c6_pos (physicalD_lt examplePrice price99.2).le).2.2.2

#print axioms arcData
#print axioms arcThird_limit
#print axioms physicalD_ratio
#print axioms params
#print axioms coeff34
#print axioms coeff34_pos
end ArcCost.Endpoint.MD
end

