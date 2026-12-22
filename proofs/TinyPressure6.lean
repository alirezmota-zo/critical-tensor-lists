import LowerMass6
import ScalarTiny6
/-! Apply pressure with one distinguished coordinate to retain summability
when several disjoint ranges of prices are used. -/
open Real Finset
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1700000

lemma ridgeScale6 {w q v : ℝ} (hw : 0 ≤ w) (hv : 0 < v) (hq : v ≤ q) (hq' : q ≤ 2*v) :
    ridge6 (q*w) ≤ 2*ridge6 (v*w) := by
  rcases hw.eq_or_lt with z|p
  · simp [← z,ridge6]
  have a := mul_le_mul_of_nonneg_right hq' p.le
  have b := one_div_le_one_div_of_le (mul_pos hv p) (mul_le_mul_of_nonneg_right hq p.le)
  unfold ridge6
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact le_min ((min_le_left _ _).trans (by linarith only [a]))
    ((min_le_right _ _).trans (by linarith only [b,show 0 < 1/(v*w) by positivity]))

variable {m : ℕ} {L : Type} [Fintype L] {Z δ q γ β lam M : ℝ} {h : ℝ → ℝ}

lemma ridgeProduct6 {f g : Fin m → ℝ} {a : ℝ} (i₀ : Fin m)
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) (hi : f i₀ ≤ a*g i₀) :
    ∏ i, f i ≤ a*∏ i, g i := by
  rw [← mul_prod_erase univ f (mem_univ i₀),← mul_prod_erase univ g (mem_univ i₀),
    ← mul_assoc]
  exact mul_le_mul hi (prod_le_prod₀ (fun i _ => hf i) (fun i _ => h i))
    (prod_nonneg (fun i _ => hf i)) ((hf i₀).trans hi)

lemma pressureRidge6 (C : Cover m L Z δ h) (hz : 0 < Z) {F : ℝ → ℝ}
    (trial : Trial6 Z h q γ β lam F) (hm : 0 < M)
    (ridge : ∀ s t : ℝ, 0 ≤ s → s ≤ t → F s - F t ≤ M*ridge6 (q*(t-s))*exp (q*(t-h s)))
    (hp : 0 < β) (hg : 0 < γ) (i₀ : Fin m) :
    exp (m*log 4-m*(q*δ+(lam+β)/q)) ≤
      (4*M*exp γ) * ∑ j, ridge6 (q*(C.hi j i₀-C.lo j i₀))*exp (-γ*stress (C.lo j) (C.hi j) q) := by
  have hq := trial.price
  let V := m*(q*δ+β/q-log 4)
  apply le_of_mul_le_mul_left _ (exp_pos V)
  rw [← exp_add,show V+((m:ℝ)*log 4-m*(q*δ+(lam+β)/q))=(m:ℝ)*(-lam/q) by unfold V; ring,
    exp_nat_mul,mul_sum,mul_sum]
  apply (imageBox6 C hz trial).trans
  apply sum_le_sum
  intro j _
  have a (i : Fin m) := C.valid j i
  let u (i : Fin m) := q*(C.hi j i-C.lo j i)
  let W (i : Fin m) := q*(C.hi j i-h (C.lo j i))+β/q-γ*dev6 (u i)
  let R := ridge6 (u i₀)
  have rp : 0 ≤ R := ridge6_nonneg (mul_nonneg hq.le (sub_nonneg.mpr (a i₀).2))
  have t (i : Fin m) : F (C.lo j i) - F (C.hi j i) ≤ exp (W i-log 4) := by
    rw [Real.exp_sub,exp_log (by norm_num : (0:ℝ)<4),div_eq_inv_mul]
    simpa only [one_div,dev6,W,u] using trial.cell _ _ (a i).1 (a i).2
  have t₀ : F (C.lo j i₀) - F (C.hi j i₀) ≤ (4*M*exp γ)*R*exp (W i₀-log 4) := by
    apply (ridge _ _ (a i₀).1 (a i₀).2).trans
    have cmp : q*(C.hi j i₀-h (C.lo j i₀)) ≤ γ+W i₀ := by
      have bd : dev6 (u i₀) ≤ 1 := min_le_left _ _
      unfold W
      linarith only [mul_le_mul_of_nonneg_left bd hg.le,div_pos hp hq]
    calc
      _ ≤ M*R*exp (γ+W i₀) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr cmp) (mul_nonneg hm.le rp)
      _ = _ := by rw [exp_add,Real.exp_sub (W i₀) (log 4),exp_log (by norm_num : (0:ℝ)<4)]; ring
  have art : ∏ i, exp (W i-log 4) ≤ exp V*exp (-γ*stress (C.lo j) (C.hi j) q) := by
    unfold stress V W u
    rw [← exp_sum,← exp_add,exp_le_exp,sum_sub_distrib,sum_sub_distrib,
      sum_add_distrib,← mul_sum,← mul_sum,sum_const,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (C.cost j) hq.le]
  refine (ridgeProduct6 i₀ (fun i => sub_nonneg.mpr
    (trial.anti (a i).1 ((a i).1.trans (a i).2) (a i).2)) t t₀).trans ?_
  refine (mul_le_mul_of_nonneg_left art (show 0 ≤ (4*M*exp γ)*R by positivity)).trans ?_
  unfold R u
  exact le_of_eq (by ring)

#print axioms ridgeScale6
#print axioms ridgeProduct6
#print axioms pressureRidge6
end ArcCost.Endpoint
end
