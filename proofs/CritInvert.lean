import LDelta
/-!
Exact conditional inversion at the first critical integer budget. No
continuity of the integer count is needed. The two fixed probe displacements
are chosen before passing to eventual estimates in the dimension.
-/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2100000
namespace CritInv

def centered (p : Physical) (a b m : ℕ) :=
  rate6 p.c6*(m*sqrt (p.E6 a b (scaled p 1) m)) - loss6 (scaled p 1) m + log (log m)/4

lemma probeBand (p : Physical) (hk : p.κ = 2) (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ probeX p B m ∧ (probeX p B m)^5 ≤ (m:ℝ)^3 :=
  band (mul_pos zero_lt_one (bitsPos p hk)) (rate6_pos p.c6_pos) B

lemma probeSpec (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) (B : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      centered p a b m ≤ B ↔
        Wide.err p.Z p.h p.c6 m (probeX p B m)
        - coeff p.c6 (physicalD p)*((probeX p B m)^2/m) + residual p B m ≤ B := by
  have hr := rate6_pos p.c6_pos
  filter_upwards [probeBand p hk B, eventually_gt_atTop 0] with m hx hm
  let x := probeX p B m
  have xp : 0 < x := zero_lt_one.trans_le hx.1
  have hL : 0 < scaled p 1 m := by unfold scaled budget; positivity
  have inv : (m:ℝ)*sqrt (p.E6 a b (scaled p 1) m) ≤ x ↔
      loss6 (scaled p 1) m ≤ center6 m-countLog p.Z p.h m ((x/m)^2) := by
    rw [mul_comm]
    simpa only [div_one,mul_one] using p.invert6 H hm hL xp (show (0:ℝ) < 1 from zero_lt_one)
  have he : rate6 p.c6*x = loss6 (scaled p 1) m - log (log m)/4 + B :=
    mul_div_cancel₀ _ hr.ne'
  refine Iff.trans (b := (m:ℝ)*sqrt (p.E6 a b (scaled p 1) m) ≤ x) ?_ ?_
  · symm
    rw [← mul_le_mul_iff_right₀ hr, he]
    unfold centered
    constructor <;> intro h <;> linarith only [h]
  · rw [inv]
    unfold Wide.err residual
    rw [show probeX p B m = x from rfl,he]
    constructor <;> intro h <;> linarith only [h]

end CritInv
open CritInv

theorem critInvert (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2)
    (hup : ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^5 ≤ (m:ℝ)^3 →
      Wide.err p.Z p.h p.c6 m x ≤ coeff p.c6 (physicalD p)*(x^2/m)+C) :
    ∃ C : ℝ, ∀ᶠ m : ℕ in atTop,
      |rate6 p.c6*(m*sqrt (p.E6 a b (scaled p 1) m)) - loss6 (scaled p 1) m
        + log (log m)/4| ≤ C := by
  obtain ⟨U,upper⟩ := hup
  obtain ⟨L,lower⟩ := critLower p hk
  let C := max (U + shift p + 1) (L - shift p + 1)
  have cU : U + shift p + 1 ≤ C := le_max_left _ _
  have cL : L - shift p + 1 ≤ C := le_max_right _ _
  refine ⟨C,?_⟩
  filter_upwards [upper,lower,probeBand p hk C,probeBand p hk (-C),
    probeSpec p H hk C,probeSpec p H hk (-C),
    (residualLimit p hk C).eventually_lt_const (show shift p < shift p+1 by linarith),
    (residualLimit p hk (-C)).eventually_const_lt (show shift p-1 < shift p by linarith)]
    with m hu hl xu xl tu tl ru rl
  change |centered p a b m| ≤ C
  apply abs_le.mpr
  constructor
  · apply le_of_lt
    apply lt_of_not_ge
    intro h
    linarith only [tl.mp h,hl _ xl.1 xl.2,rl,cL]
  · apply tu.mpr
    linarith only [hu _ xu.1 xu.2,ru,cU]

#print axioms CritInv.probeSpec
#print axioms critInvert
end ArcCost.Endpoint.MD
end
