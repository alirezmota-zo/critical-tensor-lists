import CritValid
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.Refined
lemma bandCubic {x : ℝ} {m : ℕ} (hm : 0 < m) (hx : 1 ≤ x) (h : x^3 ≤ (m:ℝ)^2) :
    x/m ≤ 1 ∧ m*(x/m)^3 ≤ 1 := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by positivity
  have hx0 := zero_lt_one.trans_le hx
  have hx1 : x ≤ m := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by positivity)
    exact h.trans (pow_le_pow_right₀ hm1 (by decide))
  refine ⟨(div_le_one hmpos).mpr hx1,?_⟩
  field_simp
  exact h
lemma thinCubic {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ m : ℕ in atTop, ∀ x : ℝ,
    1 ≤ x → x^3 ≤ (m:ℝ)^2 → x/m ≤ δ := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/δ^3))] with m hm hd
  intro x hx h
  by_contra! h'
  have ht := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h' hδ.le (by decide : 3 ≠ 0))
    (show 0 < (m:ℝ) by positivity)
  linarith only [ht, (bandCubic hm hx h).2, (div_le_iff₀ (by positivity : 0 < δ^3)).mp hd]
#print axioms bandCubic
#print axioms thinCubic
end ArcCost.Endpoint.MD.Refined
end
