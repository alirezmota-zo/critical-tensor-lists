import CubicCover
import CubicCount
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
open Refined
set_option maxHeartbeats 2000000
theorem critUpperSmallCubic (p : Physical) (hk : p.κ = 2) :
    ∃ C θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ,
      1 ≤ x → x^3 ≤ θ*(m:ℝ)^2 →
      Wide.err p.Z p.h p.c6 m x ≤ coeff p.c6 (physicalD p)*(x^2/m)+C := by
  obtain ⟨ha,hb,hk',hp⟩ := params p.c6_pos (physicalD_lt p hk).le
  have hb' : qa p.c6 < p.c6 := by linarith only [hb,ha]
  obtain ⟨J,θ,hJ,hθ,hθ1,cov⟩ := critCoverSmallCubic p hk
  obtain ⟨A,hA,cnt⟩ := threeKernelsCubic p.c6_pos ha hb' hp J
  refine ⟨log (A*J),θ,hθ,hθ1,?_⟩
  filter_upwards [cov,cnt,eventually_gt_atTop 0] with m cv cn hm
  intro x hx hx5
  have hband : x^3 ≤ (m:ℝ)^2 := hx5.trans (by simpa using mul_le_mul_of_nonneg_right hθ1 (sq_nonneg (m:ℝ)))
  obtain ⟨hd1,hd3⟩ := bandCubic hm hx hband
  have hh := cn x hx hband fun _ f hf =>
    acceptsCubic p.c6_pos ha hb' hk' hJ hm hx hd1 hd3 f hf
  obtain ⟨L,i,cv',hl⟩ := cv x hx hx5
  rw [add_comm]
  exact fromCover hm p.Z_pos hA hJ hx cv' (hl.trans (mul_le_mul_of_nonneg_right hh (by positivity)))
#print axioms critUpperSmallCubic
end ArcCost.Endpoint.MD
end
