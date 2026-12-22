import LowerGrid6

/-! Summation on a price grid of up to sqrt(m) points. The sum over boxes
requires a bound independent of the number of price samples. Separation for
every pair of price indices gives Gaussian decay away from a minimizer. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1600000
variable {m N : ℕ} {a b γ v : ℝ}

private def stride6 (a b : ℝ) := a*log 2/(2*(b+a))

private lemma stridePos6 (ha : 0 < a) (hb : 0 < b) : 0 < stride6 a b := by
  have hu := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold stride6
  positivity

private lemma distSparse6 (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    {j k : Fin N} (hjk : j < k) (w : ℝ) :
    (stride6 a b / N * ((k.val-j.val:ℕ):ℝ))^2 ≤
      dev6 (price6 a b v j*w) + dev6 (price6 a b v k*w) := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hd : (0:ℝ) < ((k.val-j.val:ℕ):ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hjk
  have hdn : ((k.val-j.val:ℕ):ℝ) ≤ N := by exact_mod_cast (show k.val-j.val ≤ N by omega)
  have hu := stridePos6 ha hb
  have hd' : stride6 a b / N * ((k.val-j.val:ℕ):ℝ) ≤ 1 := by
    calc
      _ ≤ stride6 a b / N * N := by gcongr
      _ = stride6 a b := div_mul_cancel₀ _ hn.ne'
      _ ≤ 1 := by
        unfold stride6
        rw [div_le_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
          (by norm_num : (0:ℝ)<2)) ha.le]
  obtain ⟨fj,gj⟩ := bounds6 (b:=b) ha hv j
  obtain ⟨fk,gk⟩ := bounds6 (b:=b) ha hv k
  refine incompatible6 w (lt_of_lt_of_le (by positivity) fj)
    (lt_of_lt_of_le (by positivity) fk) gj gk (by positivity) hd' (le_of_eq ?_)
  rw [Nat.cast_sub (show j.val ≤ k.val from hjk.le)]
  unfold price6 stride6
  field_simp
  ring

private lemma stressSep6 (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (hnm : (N:ℝ)^2 ≤ m) (s t : Vec m) {j k : Fin N} (hjk : j ≤ k) :
    (stride6 a b)^2 * ((k.val-j.val:ℕ):ℝ) ≤
      stress s t (price6 a b v j) + stress s t (price6 a b v k) := by
  rcases hjk.eq_or_lt with h | h
  · subst k
    rw [Nat.sub_self,Nat.cast_zero,mul_zero]
    exact add_nonneg (sum_nonneg fun _ _ => dev6_nonneg _)
      (sum_nonneg fun _ _ => dev6_nonneg _)
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  let d := ((k.val-j.val:ℕ):ℝ)
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast (show 1 ≤ k.val-j.val by omega)
  unfold stress
  rw [← sum_add_distrib]
  calc
    (stride6 a b)^2*d ≤ (stride6 a b)^2*d^2 := mul_le_mul_of_nonneg_left
      (by nlinarith) (sq_nonneg _)
    _ = (N:ℝ)^2 * (stride6 a b / N * d)^2 := by field_simp
    _ ≤ (m:ℝ) * (stride6 a b / N * d)^2 :=
      mul_le_mul_of_nonneg_right hnm (sq_nonneg _)
    _ = ∑ _ : Fin m, (stride6 a b / N * d)^2 := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ => distSparse6 ha hb hv h (t i-s i)

private lemma oneSide6 {W : Fin N → ℝ} {r c : ℝ} (hg : 0 < γ)
    (hr : r = exp (-γ*c/2)) (hr' : r < 1) (S : Finset (Fin N)) (d : Fin N → ℕ)
    (hd : ∀ k ∈ S, d k < N) (hi : Set.InjOn d ↑S)
    (hw : ∀ k ∈ S, c * (d k:ℝ) ≤ 2*W k) :
    ∑ k ∈ S, exp (-γ*W k) ≤ 1/(1-r) := by
  have hr0 : 0 < r := hr.symm ▸ exp_pos _
  have hsub : S.image d ⊆ range N := by
    intro i hii
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hii
    exact mem_range.mpr (hd k hk)
  calc
    _ ≤ ∑ k ∈ S, r^(d k) := by
      apply sum_le_sum
      intro k hk
      rw [hr,← exp_nat_mul,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (hw k hk) hg.le]
    _ = ∑ i ∈ S.image d, r^i := (sum_image hi).symm
    _ ≤ ∑ i ∈ range N, r^i := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity)
    _ ≤ _ := by
      apply (le_div_iff₀ (by linarith : 0 < 1-r)).mpr
      linarith [geom_sum_mul r N,pow_pos hr0 N]

theorem dense6 (ha : 0 < a) (hb : 0 < b) (hg : 0 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {m N : ℕ} (_ : (N:ℝ)^2 ≤ m) {v : ℝ} (_ : 0 < v)
      (s t : Vec m), ∑ j : Fin N, exp (-γ*stress s t (price6 a b v j)) ≤ K := by
  classical
  let c := (stride6 a b)^2
  let r := exp (-γ*c/2)
  have hc : 0 < c := pow_pos (stridePos6 ha hb) _
  have hr : r < 1 := exp_lt_one_iff.mpr (by nlinarith)
  have hk : 0 < 2/(1-r) := div_pos (by norm_num) (sub_pos.mpr hr)
  refine ⟨2/(1-r),hk,?_⟩
  intro m N hn v hv s t
  let W (j : Fin N) := stress s t (price6 a b v j)
  by_cases ne : (univ : Finset (Fin N)).Nonempty
  · obtain ⟨j,_,hj⟩ := exists_min_image univ W ne
    change ∑ k, exp (-γ*W k) ≤ _
    rw [← sum_filter_add_sum_filter_not univ (fun k => j ≤ k)]
    refine (add_le_add ?_ ?_).trans
      (show 1/(1-r) + 1/(1-r) ≤ 2/(1-r) by exact le_of_eq (by ring))
    · apply oneSide6 (W:=W) (c:=c) hg rfl hr _ (fun k => k.val - j.val)
      · intro k _
        exact lt_of_le_of_lt (Nat.sub_le _ _) k.isLt
      · intro k hk l hl hkl
        have hk' := (mem_filter.mp hk).2
        have hl' := (mem_filter.mp hl).2
        dsimp only at hkl
        omega
      · intro k hk
        have h := stressSep6 ha hb hv hn s t (j:=j) (k:=k) (mem_filter.mp hk).2
        change c * ((k.val-j.val:ℕ):ℝ) ≤ W j + W k at h
        linarith only [h,hj k (mem_univ k)]
    · apply oneSide6 (W:=W) (c:=c) hg rfl hr _ (fun k => j.val - k.val)
      · intro k _
        exact lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
      · intro k hk l hl hkl
        have hk' := (mem_filter.mp hk).2
        have hl' := (mem_filter.mp hl).2
        dsimp only at hkl
        omega
      · intro k hk
        have h := stressSep6 ha hb hv hn s t (j:=k) (k:=j)
          (le_of_not_ge (mem_filter.mp hk).2)
        change c * ((j.val-k.val:ℕ):ℝ) ≤ W k + W j at h
        linarith only [h,hj k (mem_univ k)]
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    exact hk.le

#print axioms dense6
end ArcCost.Endpoint
end
