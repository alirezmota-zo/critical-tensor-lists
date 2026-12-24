import CritValid
import CritAccept
import CritInvert
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
open Refined
set_option maxHeartbeats 2000000

theorem critUpper (p : Physical) (hk : p.κ = 2) :
    ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^5 ≤ (m:ℝ)^3 →
      Wide.err p.Z p.h p.c6 m x ≤ coeff p.c6 (physicalD p)*(x^2/m)+C := by
  obtain ⟨ha,hb,hk',hp⟩ := params p.c6_pos (physicalD_lt p hk).le
  have hb' : qa p.c6 < p.c6 := by linarith only [hb,ha]
  obtain ⟨J,hJ,cov⟩ := critCover p hk
  obtain ⟨A,hA,cnt⟩ := threeKernels p.c6_pos ha hb' hp J
  refine ⟨log (A*J), ?_⟩
  filter_upwards [cov,cnt,eventually_gt_atTop 0] with m cv cn hm
  intro x hx hx5
  have hh := cn x hx hx5 fun _ f hf =>
    acceptsOne p.c6_pos ha hb' hk' hJ hm hx hx5 f hf
  obtain ⟨L,i,cv',hl⟩ := cv x hx hx5
  have hx' := zero_lt_one.trans_le hx
  rw [add_comm]
  exact fromCover hm p.Z_pos hA hJ hx cv' (hl.trans (mul_le_mul_of_nonneg_right hh (by positivity)))

theorem critUniform (p : Physical) (hk : p.κ = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^5 ≤ (m:ℝ)^3 →
      |Wide.err p.Z p.h p.c6 m x - coeff p.c6 (physicalD p)*(x^2/m)| ≤ C := by
  obtain ⟨A,hA⟩ := critLower p hk
  obtain ⟨B,hB⟩ := critUpper p hk
  refine ⟨|A|+|B|+1,by positivity,?_⟩
  filter_upwards [hA,hB] with m ha hb
  intro x hx hx5
  rw [abs_le]
  constructor <;> linarith only [ha x hx hx5,hb x hx hx5,le_abs_self A,le_abs_self B,
    abs_nonneg A,abs_nonneg B]

theorem criticalResidual (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      let r := rate6 p.c6*(m*sqrt (p.E6 a b (scaled p 1) m)) - loss6 (scaled p 1) m
      |r + log (log m)/4| ≤ C ∧ r < 0 := by
  obtain ⟨A,hA⟩ := critInvert p H hk (critUpper p hk)
  have hh : Tendsto (fun m : ℕ => log (log (m:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨|A|+1,by positivity,?_⟩
  filter_upwards [hA, hh.eventually (eventually_gt_atTop (4*A))] with m h hm
  dsimp only at hm ⊢
  exact ⟨h.trans (by linarith only [le_abs_self A]), by linarith only [(abs_le.mp h).2,hm]⟩

#print axioms critUpper
#print axioms critUniform
#print axioms criticalResidual
end ArcCost.Endpoint.MD
end
