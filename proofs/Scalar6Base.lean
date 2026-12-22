import Mathlib

/-! A clipped exponential survival function for the endpoint of slope two. -/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1000000

def poly6 (S : ℝ) := S^2 + 2*log 2*S + 3*(log 2)^2
def tail6 (C q s : ℝ) := exp (-q*s)*max 0 (1-(C/q)*poly6 (q*s))

theorem tail6_cont (C q : ℝ) : Continuous (tail6 C q) := by
  unfold tail6 poly6
  fun_prop

theorem tail6_nonneg (C q s : ℝ) : 0 ≤ tail6 C q s :=
  mul_nonneg (exp_pos _).le (le_max_left _ _)

theorem tail6_anti {C q : ℝ} (hc : 0 < C) (hq : 0 < q) :
    AntitoneOn (tail6 C q) (Set.Ici 0) := by
  intro s hs t ht hst
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  have ln : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h : poly6 (q*s) ≤ poly6 (q*t) := by
    unfold poly6
    gcongr
  unfold tail6
  refine mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst (by linarith)))
    (max_le_max le_rfl ?_) (le_max_left _ _) (exp_pos _).le
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h (div_pos hc hq).le) _

theorem tail6_zero {C q : ℝ} (hq : 0 < q) (h : 3*C*(log 2)^2 ≤ q) :
    tail6 C q 0 = 1 - 3*C*(log 2)^2/q := by
  have z : 3*C*(log 2)^2/q ≤ 1 := (div_le_iff₀ hq).mpr (by linarith)
  simp only [tail6,poly6,mul_zero,exp_zero,one_mul,show (0:ℝ)^2=0 by norm_num,add_zero,zero_add]
  rw [show C/q*(3*(log 2)^2)=3*C*(log 2)^2/q by ring,max_eq_right (sub_nonneg.mpr z)]

theorem tail6_stop {C q Z : ℝ} (hc : 0 < C) (hq : 0 < q) (hz : 0 < Z)
    (h : 1 ≤ C*q*Z^2) : tail6 C q Z = 0 := by
  have ln : 0 ≤ log 2 := log_nonneg (by norm_num)
  have a : (q*Z)^2 ≤ poly6 (q*Z) := by
    unfold poly6
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have b : 1 ≤ C/q*poly6 (q*Z) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left a (div_pos hc hq).le)
    rw [show C/q*(q*Z)^2=C*q*Z^2 by field_simp]
    exact h
  rw [tail6,max_eq_left (sub_nonpos.mpr b),mul_zero]

#print axioms tail6_cont
#print axioms tail6_nonneg
#print axioms tail6_anti
#print axioms tail6_zero
#print axioms tail6_stop
end ArcCost.Endpoint
end
