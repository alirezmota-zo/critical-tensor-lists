import PhysOperational
import PhysBudgets
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 1800000

def criticalBits (p : Physical) :=
  rate6 p.c6 / (2*log 2*sqrt (coeff p.c6 (physicalD p)))

lemma bitsPos (p : Physical) (hk : p.κ = 2) : 0 < criticalBits p := by
  have hr := rate6_pos p.c6_pos
  have h := positive p hk
  unfold criticalBits
  positivity

def scaled (p : Physical) (j : ℝ) := budget (j*criticalBits p)

theorem universal (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2)
    {j : ℝ} (hj : 0 < j) :
    Tendsto (fun m : ℕ =>
      (rate6 p.c6*(m*sqrt (p.E6 a b (scaled p j) m)) - loss6 (scaled p j) m) /
        log (loss6 (scaled p j) m)) atTop (𝓝 ((j^2-1)/2)) := by
  obtain ⟨hl,hd,ht,hc,_⟩ := budgetData (mul_pos hj (bitsPos p hk))
  have hc' := positive p hk
  have hr := rate6_pos p.c6_pos
  have eq : -1/2 + 2*(j*criticalBits p*log 2)^2*coeff p.c6 (physicalD p)/(rate6 p.c6)^2 =
      (j^2-1)/2 := by
    unfold criticalBits
    rw [mul_pow,mul_pow,div_pow,mul_pow,sq_sqrt hc'.le]
    field_simp
    ring
  rw [← eq]
  exact transition p H hk hl hd ht hc

theorem cancelled (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) :
    Tendsto (fun m : ℕ =>
      (rate6 p.c6*(m*sqrt (p.E6 a b (scaled p 1) m)) - loss6 (scaled p 1) m) /
        log (loss6 (scaled p 1) m)) atTop (𝓝 0) := by
  simpa only [one_pow,sub_self,zero_div] using universal p H hk zero_lt_one

theorem signs (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2)
    {j : ℝ} (hj : 0 < j) :
    ∀ᶠ m : ℕ in atTop,
      (j < 1 → rate6 p.c6*(m*sqrt (p.E6 a b (scaled p j) m)) < loss6 (scaled p j) m) ∧
      (1 < j → loss6 (scaled p j) m < rate6 p.c6*(m*sqrt (p.E6 a b (scaled p j) m))) := by
  have t := universal p H hk hj
  have h : Tendsto (loss6 (scaled p j)) atTop atTop := budgetTop (mul_pos hj (bitsPos p hk))
  rcases lt_trichotomy j 1 with l|e|r
  · have hn : (j^2-1)/2 < 0 := by nlinarith
    filter_upwards [t.eventually_lt_const hn,h.eventually (eventually_gt_atTop 1)] with m hp hs
    refine ⟨fun _ => sub_neg.mp ?_,fun r => False.elim (l.not_ge r.le)⟩
    simpa only [zero_mul] using (div_lt_iff₀ (log_pos hs)).mp hp
  · exact Eventually.of_forall fun _ => ⟨fun l => False.elim (l.ne e),fun r => False.elim (r.ne e.symm)⟩
  · have hn : 0 < (j^2-1)/2 := by nlinarith
    filter_upwards [t.eventually_const_lt hn,h.eventually (eventually_gt_atTop 1)] with m hp hs
    refine ⟨fun l => False.elim (l.not_ge r.le),fun _ => sub_pos.mp ?_⟩
    simpa only [zero_mul] using (lt_div_iff₀ (log_pos hs)).mp hp

#print axioms universal
#print axioms cancelled
#print axioms signs
end ArcCost.Endpoint.MD
end
