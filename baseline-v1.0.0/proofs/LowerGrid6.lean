import LowerMass6
/-! A separated grid of prices. A box can have small stress at most once. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1400000
variable {m N : ℕ} {L : Type} [Fintype L] {Z δ γ B a b v β lam D : ℝ} {h : ℝ → ℝ}

/-- Absolute error is forced by two prices on any real width. -/
lemma incompatible6 {q p : ℝ} (w : ℝ)
    (hq : 0 < q) (hp : 0 < p) (hq' : q ≤ B) (hp' : p ≤ B)
    (hd : 0 < D) (hd' : D ≤ 1) (far : 2 * B * D ≤ (p-q) * log 2) :
    D^2 ≤ dev6 (q*w) + dev6 (p*w) := by
  by_contra! bad
  have close (x : ℝ) (hx : dev6 x < D^2) : |x - log 2| < D := by
    rcases min_lt_iff.mp hx with h | h
    · nlinarith
    · exact lt_of_pow_lt_pow_left₀ 2 hd.le (by rwa [sq_abs])
  have f := abs_lt.mp (close _ (lt_of_le_of_lt (le_add_of_nonneg_right (dev6_nonneg _)) bad))
  have g := abs_lt.mp (close _ (lt_of_le_of_lt (le_add_of_nonneg_left (dev6_nonneg _)) bad))
  linarith only [far, mul_lt_mul_of_pos_left f.1 hp, mul_lt_mul_of_pos_left g.2 hq,
    mul_le_mul_of_nonneg_right hq' hd.le, mul_le_mul_of_nonneg_right hp' hd.le]

def price6 (a b v : ℝ) (j : Fin N) : ℝ := (b + a/N * j.val)*v
def gap6 (a b : ℝ) (N : ℕ) : ℝ := (a*log 2/(2*(b+a)))/N

lemma bounds6 (ha : 0 < a) (hv : 0 < v) (j : Fin N) :
    b*v ≤ price6 a b v j ∧ price6 a b v j ≤ (b+a)*v := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  unfold price6
  constructor
  · gcongr
    exact le_add_of_nonneg_right (by positivity)
  · apply mul_le_mul_of_nonneg_right _ hv.le
    apply add_le_add le_rfl
    rw [div_mul_eq_mul_div,div_le_iff₀ hn]
    gcongr
    exact j.isLt.le

lemma sparse6 (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    {j k : Fin N} (hjk : j < k) (w : ℝ) :
    (gap6 a b N)^2 ≤ dev6 (price6 a b v j*w) + dev6 (price6 a b v k*w) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' : (0:ℝ) < N := by linarith
  have hu := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hD : gap6 a b N ≤ 1 := by
    unfold gap6
    apply div_le_of_le_mul₀ hn'.le zero_le_one
    rw [one_mul]
    refine le_trans ?_ hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ)<2)) ha.le]
  obtain ⟨fj,gj⟩ := bounds6 (b:=b) ha hv j
  obtain ⟨fk,gk⟩ := bounds6 (b:=b) ha hv k
  refine incompatible6 w (lt_of_lt_of_le (by positivity) fj)
    (lt_of_lt_of_le (by positivity) fk) gj gk (by unfold gap6; positivity) hD ?_
  have hj : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show j.val+1 ≤ k.val from hjk)
  have e := mul_le_mul_of_nonneg_left hj (show 0 ≤ a/N*v*log 2 by positivity)
  unfold gap6 price6
  rw [show 2*((b+a)*v)*(a*log 2/(2*(b+a))/N)=a/N*v*log 2 by field_simp]
  linarith only [e]

lemma gridBound6 (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (hg : 0 < γ) (s t : Vec m)
    (nt : log N ≤ γ * (m*(gap6 a b N)^2/2)) :
    ∑ j : Fin N, exp (-γ*stress s t (price6 a b v j)) ≤ 2 := by
  classical
  let T := (m:ℝ)*(gap6 a b N)^2/2
  let W (j : Fin N) := stress s t (price6 a b v j)
  have sep (j k : Fin N) (hne : j ≠ k) : 2*T ≤ W j + W k := by
    unfold W stress
    rw [← sum_add_distrib,show 2*T = ∑ _ : Fin m, (gap6 a b N)^2 by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; unfold T; ring]
    apply sum_le_sum
    intro i _
    rcases lt_or_gt_of_ne hne with h | h
    · exact sparse6 ha hb hv h _
    · rw [add_comm]
      exact sparse6 ha hb hv h _
  let R := univ.filter fun j : Fin N => W j < T
  have small : R.card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    by_contra e
    linarith only [(mem_filter.mp hj).2,(mem_filter.mp hk).2,sep j k e]
  change ∑ j, exp (-γ*W j) ≤ 2
  rw [← sum_filter_add_sum_filter_not univ (fun j => W j < T)]
  refine (add_le_add ?_ ?_).trans (show (1:ℝ)+1≤2 by norm_num)
  · refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun j _ => exp_le_one_iff.mpr ?_).trans ?_
    · apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
      exact sum_nonneg fun i _ => dev6_nonneg _
    · simpa using (show (R.card:ℝ) ≤ 1 by exact_mod_cast small)
  · refine (sum_le_sum (g:=fun _ => exp (-γ*T)) fun j hj =>
        exp_le_exp.mpr (mul_le_mul_of_nonpos_left (not_lt.mp (mem_filter.mp hj).2)
          (by linarith))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (show _ ≤ N from (card_filter_le _ _).trans (by simp))) (exp_pos _).le).trans ?_
    by_cases hn : N = 0
    · simp [hn]
    rw [← exp_log (show 0 < (N:ℝ) from Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)),← exp_add,
      exp_le_one_iff]
    unfold T
    linarith
#print axioms gridBound6
end ArcCost.Endpoint
end
