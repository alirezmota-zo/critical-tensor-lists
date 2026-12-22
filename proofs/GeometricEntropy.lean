import EndpointMinimum
open Filter Topology Real
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1100000

def geom (a : ℝ) (j : ℕ) : ℝ := (1-(1+a)⁻¹)*((1+a)⁻¹)^j

theorem geometricEntropy {a : ℝ} (ha : 0 < a) :
    (∀ j, 0 < geom a j) ∧ HasSum (geom a) 1 ∧
    HasSum (fun j => -(geom a j)*Real.log (geom a j)) (entropy a) := by
  let r := (1+a)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have h : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have u := sub_pos.mpr h
  have v : 1-r = a/(1+a) := by unfold r; field_simp; ring
  have p : HasSum (geom a) 1 := by
    have g := (hasSum_geometric_of_lt_one hr.le h).mul_left (1-r)
    rw [mul_inv_cancel₀ u.ne'] at g
    exact g
  have e : HasSum (fun j : ℕ => (j:ℝ) * geom a j) (1/a) := by
    have g := (hasSum_coe_mul_geometric_of_norm_lt_one
      (show ‖r‖ < 1 by rw [Real.norm_eq_abs,abs_of_pos hr]; exact h)).mul_left (1-r)
    rw [show (1-r)*(r/(1-r)^2) = 1/a by rw [v]; unfold r; field_simp] at g
    exact g.congr_fun (fun i => by symm; change (1-r)*(i*r^i) = i*((1-r)*r^i); ring)
  refine ⟨fun j => mul_pos u (pow_pos hr _),p,?_⟩
  have g := (p.mul_right (-log (1-r))).add (e.mul_right (-log r))
  have y : 1*(-log (1-r)) + (1/a)*(-log r) = entropy a := by
    rw [v,log_div ha.ne' (by positivity)]
    unfold entropy r
    rw [Real.log_inv]; ring
  rw [y] at g
  apply g.congr_fun
  intro j
  symm
  change (1-r)*r^j*(-log (1-r)) + j*((1-r)*r^j)*(-log r) =
    -((1-r)*r^j)*log ((1-r)*r^j)
  rw [Real.log_mul u.ne' (by positivity),Real.log_pow]; ring

theorem lowSlope : Tendsto (fun a : ℝ => entropy a + Real.log a) (𝓝[>] 0) (𝓝 1) := by
  have t : Tendsto (fun a : ℝ => 1+a) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
      (show Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have q : Tendsto (fun a : ℝ => Real.log (1+a)/a) (𝓝[>] 0) (𝓝 1) := by
    have u : Tendsto (fun a : ℝ => (1+a)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using t.inv₀ (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' u tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha
      change (0:ℝ) < a at ha
      rw [le_div_iff₀ ha]
      exact le_trans (le_of_eq (by field_simp; ring)) (one_sub_inv_le_log_of_pos (by positivity))
    · filter_upwards [self_mem_nhdsWithin] with a ha
      change (0:ℝ) < a at ha
      rw [div_le_iff₀ ha]
      linarith only [log_le_sub_one_of_pos (by positivity : (0:ℝ)<1+a)]
  simpa [entropy,Function.comp_def] using q.add (t.log (by norm_num))

lemma reciprocal {a : ℝ} (ha : 0 < a) : entropy a⁻¹ = a * entropy a := by
  have w : 1+a⁻¹ = (1+a)/a := by field_simp; ring
  rw [entropy,entropy,w,Real.log_div (by positivity) ha.ne',Real.log_inv]
  field_simp
  ring

theorem highSlope :
    Tendsto (fun a : ℝ => a * entropy a - Real.log a) atTop (𝓝 1) := by
  apply (lowSlope.comp tendsto_inv_atTop_nhdsGT_zero).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  simp only [Function.comp_apply,reciprocal ha,Real.log_inv,sub_eq_add_neg]

#print axioms geometricEntropy
#print axioms lowSlope
#print axioms reciprocal
#print axioms highSlope
end ArcCost.Endpoint
end
