import GeneralCubicCover
import GeneralCubicCount
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
open Refined
set_option maxHeartbeats 2000000
theorem critUpperGeneral {B : ℝ} (hB : 1 ≤ B) (p : Physical) (hk : p.κ = 2) :
    ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ x : ℝ,
      1 ≤ x → x^3 ≤ B*(m:ℝ)^2 →
      Wide.err p.Z p.h p.c6 m x ≤ coeff p.c6 (physicalD p)*(x^2/m)+C := by
  obtain ⟨ha,hb,hk',hp⟩ := params p.c6_pos (physicalD_lt p hk).le
  have hb' : qa p.c6 < p.c6 := by linarith only [hb,ha]
  obtain ⟨J,hJ,cov⟩ := critCoverGeneral hB p hk
  obtain ⟨A,hA,cnt⟩ := threeKernelsGeneral B p.c6_pos ha hb' hp J
  refine ⟨log (A*J),?_⟩
  filter_upwards [cov,cnt,eventually_gt_atTop 0,thinGeneral (B:=B) (show 0 < (1:ℝ) by norm_num)] with m cv cn hm thin
  intro x hx hx5
  have hd1 := thin x hx hx5
  have hd3 := reserveGeneral hm hx5
  have hh := cn x hx hx5 fun _ f hf =>
    acceptsGeneral p.c6_pos ha hb' hk' hJ hm hx hd1 hd3 f hf
  obtain ⟨L,i,cv',hl⟩ := cv x hx hx5
  rw [add_comm]
  exact fromCover hm p.Z_pos hA hJ hx cv' (hl.trans (mul_le_mul_of_nonneg_right hh (by positivity)))
#print axioms critUpperGeneral
end ArcCost.Endpoint.MD
end
