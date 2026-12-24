import Count6Central
import Count6Tilt

/-! Count the compositions with abnormally small truncated square sum.
The tilt and saving depend only on the threshold, uniformly in m and K.
Specializing to K=m+1 gives the bound at the critical radius. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1600000

def atypical (m : ℕ) (H A : ℝ) :=
  (comps m (m+1)).filter (fun f => ∑ i, min (((f i).val:ℝ)^2) H ≤ A*m)

private lemma cancelTilt (m K : ℕ) (s A b : ℝ) :
    (2 * exp (-s*A-b))^m =
    (2:ℝ)^(m+K) * exp (-b*m) * ((1/2:ℝ)^K * exp (-s*(A*m))) := by
  calc
    _ = 2^m * exp (-b*m + -s*(A*m)) := by
      rw [mul_pow,← exp_nat_mul]
      congr 2
      ring
    _ = 2^m * (2*(1/2:ℝ))^K * (exp (-b*m) * exp (-s*(A*m))) := by
      rw [show (2:ℝ)*(1/2)=1 by norm_num,one_pow,mul_one,exp_add]
    _ = _ := by rw [pow_add,mul_pow]; ring

theorem atypicalUniform {A : ℝ} (ha : A < 3) :
    ∃ H b : ℝ, 0 < H ∧ 0 < b ∧ ∀ m K : ℕ,
      (((comps m K).filter (fun f =>
        ∑ i, min (((f i).val:ℝ)^2) H ≤ A*m)).card : ℝ) ≤
        (2:ℝ)^(m+K) * exp (-b*m) := by
  obtain ⟨H,b,s,hh,hb,hs,ht⟩ := smallTilt ha
  refine ⟨H,b,hh,hb,fun m K => ?_⟩
  let X (j : ℕ) := min ((j:ℝ)^2) H
  let F := (comps m K).filter (fun f => ∑ i, X (f i).val ≤ A*m)
  let w (_ : Fin m) (j : Fin (K+1)) := (1/2:ℝ)^j.val * exp (-s*X j.val)
  have hw (i : Fin m) : ∑ j, w i j ≤ 2 * exp (-s*A-b) := by
    unfold w
    rw [Fin.sum_univ_eq_sum_range (fun j => (1/2:ℝ)^j * exp (-s*X j))]
    exact ht (K+1)
  have hw0 (i : Fin m) (j : Fin (K+1)) : 0 ≤ w i j := by unfold w; positivity
  have hprod (f : Fin m → Fin (K+1)) (hf : f ∈ F) :
      (1/2:ℝ)^K * exp (-s*(A*m)) ≤ ∏ i, w i (f i) := by
    have htot := (mem_filter.mp (mem_filter.mp hf).1).2
    have hle := (mem_filter.mp hf).2
    unfold w
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,htot,← exp_sum,← mul_sum]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr hs.le))) (by positivity)
  apply le_of_mul_le_mul_right _
    (show 0 < (1/2:ℝ)^K * exp (-s*(A*m)) by positivity)
  calc
    (F.card : ℝ) * ((1/2:ℝ)^K * exp (-s*(A*m))) ≤ ∑ f ∈ F, ∏ i, w i (f i) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum hprod
    _ ≤ ∑ f : Fin m → Fin (K+1), ∏ i, w i (f i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ =>
        prod_nonneg fun i _ => hw0 i (f i))
    _ = ∏ i, ∑ j, w i j := (Fintype.prod_sum w).symm
    _ ≤ ∏ _ : Fin m, 2 * exp (-s*A-b) := prod_le_prod₀
      (fun i _ => sum_nonneg fun j _ => hw0 i j) (fun i _ => hw i)
    _ = (2 * exp (-s*A-b))^m := by simp
    _ = _ := cancelTilt m K s A b

theorem atypicalBound {A : ℝ} (ha : A < 3) :
    ∃ H b : ℝ, 0 < H ∧ 0 < b ∧ ∀ m : ℕ,
      ((atypical m H A).card : ℝ) ≤ 2 * (4:ℝ)^m * exp (-b*m) := by
  obtain ⟨H,b,hh,hb,h⟩ := atypicalUniform ha
  refine ⟨H,b,hh,hb,fun m => (h m (m+1)).trans_eq ?_⟩
  rw [show m+(m+1) = 2*m+1 by omega,pow_succ, pow_mul]
  ring

#print axioms sharpComps
#print axioms atypical
#print axioms atypicalUniform
#print axioms atypicalBound
end ArcCost.Endpoint
end
