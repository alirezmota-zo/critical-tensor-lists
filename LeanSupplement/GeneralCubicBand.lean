import CubicBand
import CubicWindowScalar
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.Refined
lemma reserveGeneral {x B : ℝ} {m : ℕ} (hm : 0 < m) (h : x^3 ≤ B*(m:ℝ)^2) :
    m*(x/m)^3 ≤ B := by
  field_simp
  simpa [mul_comm] using h
lemma thinGeneral {δ B : ℝ} (hδ : 0 < δ) : ∀ᶠ m : ℕ in atTop, ∀ x : ℝ,
    1 ≤ x → x^3 ≤ B*(m:ℝ)^2 → x/m ≤ δ := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (B/δ^3))] with m hm hd
  intro x _hx h
  by_contra! h'
  have ht := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h' hδ.le (by decide : 3 ≠ 0))
    (show 0 < (m:ℝ) by positivity)
  linarith only [ht, reserveGeneral hm h, (div_le_iff₀ (by positivity : 0 < δ^3)).mp hd]
#print axioms reserveGeneral
#print axioms thinGeneral
end ArcCost.Endpoint.MD.Refined
end
