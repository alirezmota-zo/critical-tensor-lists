import Curve6
import Lower6
/-! Exact inversion of the count against the finite integer threshold. -/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1400000

def center6 (m : ℕ) : ℝ := m*log 4+(1/2)*log m

def loss6 (L : ℕ → ℕ) (m : ℕ) : ℝ := center6 m-log (L m)

namespace Physical
variable (p : Physical) {a b : ℕ}

theorem curve6 (hk : p.κ = 2) : Curved6 p.Z p.c6 p.h :=
  ⟨p.Z_pos,p.c6_pos,fun s hs hs' => p.c6_lower hk s ⟨hs,hs'⟩,
    fun _ hc => p.c6_upper hk hc⟩

def E6 (a b : ℕ) (L : ℕ → ℕ) (m : ℕ) := p.excess a b m (Fin (L m))

lemma invert6 (H : p.Match a b) {L : ℕ → ℕ} {m : ℕ} (hm : 0 < m)
    (hl : 0 < L m) {r g : ℝ} (hr : 0 < r) (hg : 0 < g) :
    sqrt (p.E6 a b L m) * (m/g) ≤ r ↔
      loss6 L m/g ≤ (center6 m-countLog p.Z p.h m ((r*g/m)^2))/g := by
  let _ : NeZero (L m) := ⟨hl.ne'⟩
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  rw [← le_div_iff₀ (div_pos mp hg), div_div_eq_mul_div,Real.sqrt_le_iff]
  rw [and_iff_right (by positivity),E6,p.threshold H hm (by positivity),
    Fintype.card_fin,div_le_div_iff_of_pos_right hg,loss6,sub_le_sub_iff_left]

/-- A real-valued scale g tending to infinity can fluctuate arbitrarily. Only
the signed loss divided by g enters the limit. -/
lemma invertLimit6 (H : p.Match a b) {L : ℕ → ℕ} (hl : ∀ᶠ m in atTop, 0 < L m)
    {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) {d : ℝ}
    (hd : Tendsto (fun m => loss6 L m/g m) atTop (𝓝 d))
    (count : ∀ r : ℝ, 0 < r →
      Tendsto (fun m => (center6 m-countLog p.Z p.h m ((r*g m/m)^2))/g m)
        atTop (𝓝 (r*rate6 p.c6))) :
    Tendsto (fun m => p.E6 a b L m * ((m:ℝ)/g m)^2)
      atTop (𝓝 ((max 0 d/rate6 p.c6)^2)) := by
  have hp := rate6_pos p.c6_pos
  have tend : Tendsto (fun m => sqrt (p.E6 a b L m) * (m/g m))
      atTop (𝓝 (max 0 d/rate6 p.c6)) := by
    apply tendsto_order.2
    constructor
    · intro r hr
      by_cases hr' : r < 0
      · filter_upwards [hg.eventually (eventually_gt_atTop 0)] with m hm
        exact lt_of_lt_of_le hr' (by positivity)
      obtain ⟨s,hs,hs'⟩ := exists_between hr
      have sp := lt_of_le_of_lt (not_lt.mp hr') hs
      have sd : s*rate6 p.c6 < d := by
        have y := (lt_div_iff₀ hp).mp hs'
        exact (lt_max_iff.mp y).resolve_left (not_lt_of_ge (mul_pos sp hp).le)
      filter_upwards [hl,hg.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0,
        (count s sp).eventually_lt hd sd] with m hm hgm hm' h
      exact hs.trans (lt_of_not_ge fun hz => not_le.mpr h
        ((p.invert6 H hm' hm sp hgm).mp hz))
    · intro r hr
      obtain ⟨s,hs,hs'⟩ := exists_between hr
      have sp : 0 < s := (div_nonneg (le_max_left _ _) hp.le).trans_lt hs
      have sd := lt_of_le_of_lt (le_max_right 0 d) ((div_lt_iff₀ hp).mp hs)
      filter_upwards [hl,hg.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0,
        hd.eventually_lt (count s sp) sd] with m hm hgm hm' h
      exact ((p.invert6 H hm' hm sp hgm).mpr h.le).trans_lt hs'
  refine (tend.pow 2).congr' ?_
  filter_upwards [hl,eventually_gt_atTop 0] with m lm hm
  let _ : NeZero (L m) := ⟨lm.ne'⟩
  rw [mul_pow, E6, Real.sq_sqrt (p.positive H hm).le]
#print axioms invertLimit6
end Physical
end ArcCost.Endpoint
end
