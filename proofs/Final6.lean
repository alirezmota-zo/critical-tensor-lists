import SharpWindow6
import SharpInverse6
import Exact6
import InverseTiny6
import Flower6
/-! The critical window for integer list budgets. -/
open Real Filter Finset Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 2200000

lemma logCube6 : Tendsto (fun m : ℕ => (log m)^3/m) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have d : Tendsto (fun x : ℝ => log x ^ 3/x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,Real.rpow_ofNat] using h
  exact d.comp tendsto_natCast_atTop_atTop

namespace Physical
variable (p : Physical) {a b : ℕ} {L : ℕ → ℕ}

theorem secondOrder6 (H : p.Match a b) (hk : p.κ = 2)
    (hl : ∀ᶠ m in atTop, 0 < L m) (ht : Tendsto (loss6 L) atTop atTop)
    (hs : Tendsto (fun m => (loss6 L m)^3/m) atTop (𝓝 0)) :
    ∃ A : ℝ, ∀ᶠ m : ℕ in atTop,
      |rate6 p.c6*(m*sqrt (p.E6 a b L m)) - loss6 L m + (1/2)*log (loss6 L m)| ≤ A :=
  p.invertSharp6 H hl ht hs (p.precise6 hk)

theorem logLog6 (H : p.Match a b) (hk : p.κ = 2) :
    ∃ A : ℝ, ∀ᶠ m : ℕ in atTop,
      |2*rate6 p.c6*(m*sqrt (p.excess a b m (Fin (4^m)))) - log m + log (log m)| ≤ A := by
  let L := fun m : ℕ => (4:ℕ)^m
  have loss : loss6 L = fun m : ℕ => (1/2)*log m := by
    funext m
    simp only [loss6,center6,L,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    ring
  have ht : Tendsto (loss6 L) atTop atTop := by
    rw [loss]
    exact log6_top.const_mul_atTop (by norm_num)
  have hs : Tendsto (fun m => (loss6 L m)^3/m) atTop (𝓝 0) := by
    rw [loss]
    simpa only [mul_pow,mul_div_assoc,mul_zero] using logCube6.const_mul ((1/2:ℝ)^3)
  obtain ⟨A,hA⟩ := p.secondOrder6 H hk (L:=L)
      (Eventually.of_forall fun m => by unfold L; positivity) ht hs
  refine ⟨2*A+log 2,?_⟩
  filter_upwards [hA,log6_top.eventually (eventually_gt_atTop 0)] with m h hm
  rw [loss] at h
  dsimp only [L,E6] at h
  rw [log_mul (by norm_num) hm.ne',Real.log_div (by norm_num) (by norm_num),log_one] at h
  have u := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  obtain ⟨l,r⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith only [l,u],by linarith only [r]⟩

#print axioms secondOrder6
#print axioms logLog6
end Physical
end ArcCost.Endpoint
end
