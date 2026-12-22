import WideDefs

open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.Wide
set_option maxHeartbeats 1800000

def tiltParam (m : ℕ) (c x : ℝ) := 4*log 2*sqrt (c/3)*(x/m)
def allowance (m : ℕ) (c M x : ℝ) :=
  2*log 2+4*log 2*sqrt c*(x/sqrt m)+(800*(log 2)^2*c-log 2*M)*(x^2/m)
def mass (m : ℕ) (c M x : ℝ) :=
  64/sqrt m * exp (m*log 4-rate6 c*x+allowance m c M x)
def tail (m K : ℕ) (c M x : ℝ) :=
  exp (-(log 2)*max 0 (gap m K c M x))

theorem scaleIdentity {m K : ℕ} {c M x : ℝ} (hm : 2 ≤ m) (hc : 0 < c) :
    exp (2*log 2*(1+2*sqrt c*(x/sqrt m))) *
    (32*(2:ℝ)^(m+K)/sqrt m * exp (150*m*(tiltParam m c x)^2)) =
    mass m c M x * exp (-(log 2)*gap m K c M x) * exp (2*log 2*gap m K c M x) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have sq := Real.sq_sqrt (show 0 ≤ c/3 by positivity)
  have lg : log 4 = 2*log 2 := by
    rw [show (4:ℝ)=2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  have ht : 150*m*(tiltParam m c x)^2 = 800*(log 2)^2*c*(x^2/m) := by
    unfold tiltParam
    rw [mul_pow, mul_pow, sq]
    field_simp
    ring
  have pow : (2:ℝ)^(m+K) = exp (((m:ℝ)+K)*log 2) := by
    rw [← Nat.cast_add,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [ht,pow]
  unfold mass
  rw [show 64/sqrt (m:ℝ) = 32/sqrt (m:ℝ)*exp (log 2) by
    rw [Real.exp_log (by norm_num)]; ring]
  rw [show ∀ a b d : ℝ, a*(32*b/sqrt (m:ℝ)*d) = 32/sqrt (m:ℝ)*a*b*d by
        intros; ring]
  simp only [mul_assoc,← Real.exp_add]
  unfold allowance rate6 gap
  rw [lg]
  ring_nf

theorem shellOne {m K : ℕ} {c M x : ℝ} (hm : 2 ≤ m) (hc : 0 < c)
    (bound : (∑ f ∈ comps m K, exp (tiltParam m c x * max 0 (3*m-Q (fun i => (f i).val)))) ≤
     32 * (2:ℝ)^(m+K) / sqrt m * exp (150*m*(tiltParam m c x)^2)) :
    ((stopped m K c M x).card:ℝ) ≤ mass m c M x * exp (-(log 2)*gap m K c M x) := by
  let T := fun f : Fin m → Fin (K+1) =>
    exp (tiltParam m c x * max 0 (3*m-Q (fun i => (f i).val)))
  let a := 2*log 2*(1+2*sqrt c*(x/sqrt m))
  have ht (f) (hf : f ∈ stopped m K c M x) :
      exp (2*log 2*gap m K c M x) ≤ exp a * T f := by
    have u := (mem_filter.mp hf).2.2
    unfold T
    rw [←Real.exp_add]
    apply exp_le_exp.mpr
    apply le_trans (mul_le_mul_of_nonneg_left u (by positivity))
    unfold a ceilingGap tiltParam
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_right _ (exp_pos (2*log 2*gap m K c M x))
  rw [←scaleIdentity hm hc]
  calc
    _ = ∑ _ ∈ stopped m K c M x, exp (2*log 2*gap m K c M x) := by simp
    _ ≤ ∑ f ∈ stopped m K c M x, exp a * T f := sum_le_sum ht
    _ ≤ ∑ f ∈ comps m K, exp a * T f :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun f _ _ => (mul_pos (exp_pos _) (exp_pos _)).le)
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left bound (exp_pos a).le

theorem shellDiff {m K : ℕ} {c M x : ℝ} (hm : 2 ≤ m) (hc : 0 < c)
    (bound : (∑ f ∈ comps m K, exp (tiltParam m c x * max 0 (3*m-Q (fun i => (f i).val)))) ≤
     32 * (2:ℝ)^(m+K) / sqrt m * exp (150*m*(tiltParam m c x)^2)) :
    ((stopped m K c M x).card:ℝ) ≤ 2*mass m c M x * (tail m K c M x - tail m (K+1) c M x) := by
  have nxt : gap m (K+1) c M x = gap m K c M x+1 := by
    unfold gap; push_cast; ring
  by_cases h : 0 ≤ gap m K c M x
  · refine (shellOne (M:=M) hm hc bound).trans ?_
    unfold tail
    rw [nxt,max_eq_right h,max_eq_right (by linarith : 0 ≤ gap m K c M x + 1),
      mul_add, mul_one, exp_add, exp_neg, exp_log (by norm_num)]
    exact le_of_eq (by ring)
  · have hn : stopped m K c M x = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun _ e => h (mem_filter.mp e).2.1
    rw [hn,card_empty,Nat.cast_zero]
    apply mul_nonneg (by unfold mass; positivity)
    apply sub_nonneg.mpr
    unfold tail
    rw [nxt]
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (max_le_max le_rfl (by linarith)) (by
      exact neg_nonpos.mpr (log_nonneg (by norm_num)))

theorem shells {m : ℕ} {c M x : ℝ} (hm : 2 ≤ m) (hc : 0 < c)
    (bound : ∀ K : ℕ, (∑ f ∈ comps m K, exp (tiltParam m c x * max 0 (3*m-Q (fun i => (f i).val)))) ≤
     32 * (2:ℝ)^(m+K) / sqrt m * exp (150*m*(tiltParam m c x)^2)) :
    (∑ K ∈ range (m+2), ((stopped m K c M x).card : ℝ)) ≤ 2*mass m c M x := by
  let g := fun K => tail m K c M x
  have h : ∀ n, ∑ K ∈ range n, (g K - g (K+1)) = g 0 - g n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  refine (sum_le_sum (s:=range (m+2)) (fun K _ => shellDiff (M:=M) hm hc (bound K))).trans ?_
  rw [←mul_sum,h]
  apply mul_le_of_le_one_right (by unfold mass; positivity)
  refine (sub_le_self _ (exp_pos _).le).trans ?_
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (log_nonneg (by norm_num))) (le_max_left _ _)

end ArcCost.Endpoint.Wide
end
