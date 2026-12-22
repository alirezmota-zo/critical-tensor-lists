import Count6

/-! Uniform quantitative lower-tail estimate for the truncated square
score. A quartic polynomial is the exact tail in the finite weighted
geometric sum. Thus no moment-limit or convergence assumption is needed. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1800000

private lemma majorize6 {s H y : ℝ} (hs : 0 < s) (hh : 0 < H) (he : s*H = 1)
    (hy : 0 ≤ y) : exp (-s*min y H) ≤ 1-s*y+s^2*y^2 := by
  rcases le_total y H with h | h
  · rw [min_eq_left h,neg_mul,exp_neg,← one_div]
    have hp : 0 < 1+s*y := by positivity
    refine (div_le_div_of_nonneg_left zero_le_one hp
      (show 1+s*y ≤ exp (s*y) by linarith only [add_one_le_exp (s*y)])).trans ?_
    rw [div_le_iff₀ hp]
    linarith only [show 0 ≤ (s*y)^3 by positivity]
  · rw [min_eq_right h]
    have hsy : 1 ≤ s*y := he ▸ mul_le_mul_of_nonneg_left h hs.le
    refine (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hs.le) hh.le)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hsy (show 0 ≤ s*y by positivity)]

private def tailPoly6 (s n : ℝ) :=
  2-s*(2*n^2+4*n+6)+s^2*(2*n^4+8*n^3+36*n^2+104*n+150)

private lemma weightedGeom6 (s : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (1/2:ℝ)^j*(1-s*(j:ℝ)^2+s^2*((j:ℝ)^2)^2) =
      2-6*s+150*s^2-(1/2:ℝ)^n*tailPoly6 s n := by
  induction n with
  | zero => simp [tailPoly6]; ring
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,pow_succ (1/2:ℝ)]
    unfold tailPoly6
    ring

private lemma tailPoly6_nonneg (s : ℝ) (n : ℕ) : 0 ≤ tailPoly6 s n := by
  have he : tailPoly6 s n =
      (1-s*((n:ℝ)^2+2*n+3))^2 + 1 + s^2*((n:ℝ)^4+4*n^3+26*n^2+92*n+141) := by
    unfold tailPoly6
    ring
  rw [he]
  positivity

private lemma explicitTilt6 {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    ∑ j ∈ range n, (1/2:ℝ)^j * exp (-(1/(300*x))*min ((j:ℝ)^2) (300*x)) ≤
      2*exp (-(1/(300*x))*(3-1/x)-1/(600*x^2)) := by
  let s := 1/(300*x)
  have hxp : 0 < x := by linarith
  have hs : 0 < s := by unfold s; positivity
  have he : s*(300*x) = 1 := by unfold s; field_simp
  calc
    _ ≤ ∑ j ∈ range n, (1/2:ℝ)^j*(1-s*(j:ℝ)^2+s^2*((j:ℝ)^2)^2) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (majorize6 hs (by positivity) he (sq_nonneg _)) (by positivity)
    _ ≤ 2-6*s+150*s^2 := by
      rw [weightedGeom6]
      exact sub_le_self _ (mul_nonneg (by positivity) (tailPoly6_nonneg s n))
    _ = 2*((-s*(3-1/x)-1/(600*x^2))+1) - 1/(600*x^2) := by
      unfold s
      field_simp
      ring
    _ ≤ 2*((-s*(3-1/x)-1/(600*x^2))+1) := sub_le_self _ (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num)

private lemma cancelFiniteTilt6 (m K : ℕ) (s A b : ℝ) :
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

private lemma finiteTiltCount6 {s H A b : ℝ} (hs : 0 < s)
    (ht : ∀ n : ℕ, ∑ j ∈ range n, (1/2:ℝ)^j * exp (-s*min ((j:ℝ)^2) H) ≤
      2*exp (-s*A-b)) (m K : ℕ) :
    (((comps m K).filter (fun f =>
      ∑ i, min (((f i).val:ℝ)^2) H ≤ A*m)).card : ℝ) ≤
      (2:ℝ)^(m+K) * exp (-b*m) := by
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
    _ = _ := cancelFiniteTilt6 m K s A b

theorem exactAtypical6 {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    ((atypical m (300*x) (3-1/x)).card : ℝ) ≤
    2*(4:ℝ)^m * exp (-(1/(600*x^2))*m) := by
  have hxp : 0 < x := by linarith
  refine (finiteTiltCount6 (show 0 < 1/(300*x) by positivity)
    (explicitTilt6 hx) m (m+1)).trans_eq ?_
  rw [show m+(m+1) = 2*m+1 by omega,pow_succ,pow_mul]
  ring

#print axioms exactAtypical6
end ArcCost.Endpoint
end
