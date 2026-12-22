import Final6
/-! This file uses exactly the two endpoint inequalities of the manuscript.
All higher-level threshold parameters and comparison hypotheses are discharged. -/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1600000

theorem allCounts6 {h : ℝ → ℝ} {Z c D z : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hz : 0 < z) (hzZ : z ≤ Z)
    (lower : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s)
    (upper : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3) :
    (∃ t R : ℝ, 0 < t ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^3 ≤ t*m →
      |countLog Z h m ((x/m)^2) - center6 m + (1/2)*log x + rate6 c*x| ≤ R) ∧
    (∃ R : ℝ, 0 < R ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 0 < x → x ≤ 1 →
      |countLog Z h m ((x/m)^2) - center6 m - log (1-log x)| ≤ R) ∧
    (∀ ε : ℝ, 0 < ε → ∃ t R : ℝ, 0 < t ∧ 0 < R ∧
      ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x ≤ t*m →
        |center6 m-countLog Z h m ((x/m)^2)-rate6 c*x| ≤ ε*x+R) := by
  have H : Curved6 Z c h := by
    refine ⟨hz.trans_le hzZ,hc,lower,?_⟩
    intro C hC
    refine ⟨min z ((C-c)/D),lt_min hz (div_pos (sub_pos.mpr hC) hD),?_⟩
    intro s hs
    obtain ⟨l,u⟩ := le_min_iff.mp hs.2
    refine (upper s ⟨hs.1,l⟩).trans ?_
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hD).mp u) (sq_nonneg s)]
  refine ⟨sharpWindow6 H hD hz upper,tiny6 H,?_⟩
  intro ε he
  obtain ⟨t,R,ht,a⟩ := uniform6 H he
  refine ⟨t,max 1 R,ht,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [a] with m hm x hx hx'
  exact (hm x hx hx').trans (add_le_add le_rfl (le_max_right 1 R))

#print axioms allCounts6
end ArcCost.Endpoint
end
