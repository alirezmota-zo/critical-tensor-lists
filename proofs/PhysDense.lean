import PhysMass
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000
variable {m N : ℕ} {a b γ v c : ℝ}

def clear (c r : ℝ) := ∀ q : ℝ, r ≤ q → -(log 2)/8 ≤ bias c/q

theorem clearAbove (c : ℝ) : ∃ r : ℝ, 0 < r ∧ clear c r := by
  have h : Tendsto (fun q : ℝ => bias c/q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hp : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨r,g⟩ := eventually_atTop.mp (h.eventually_const_lt (by linarith : -(log 2)/8 < 0))
  exact ⟨max 1 r,by positivity,fun q hq => (g q ((le_max_right _ _).trans hq)).le⟩

lemma penPos (c q s t : ℝ) : 0 ≤ penalty c q s t := le_min zero_le_one (sq_nonneg _)

lemma incompatible {q p B D : ℝ} (s t : ℝ)
    (hq : 0 < q) (hp : 0 < p) (hq' : q ≤ B) (hp' : p ≤ B)
    (hd : 0 < D) (hd' : D ≤ 1) (far : 2 * B * D ≤ (p-q) * (log 2/4))
    (hqp : q ≤ p) (bq : -(log 2)/8 ≤ bias c/q) (bp : -(log 2)/8 ≤ bias c/p) :
    D^2 ≤ penalty c q s t + penalty c p s t := by
  by_contra! bad
  have close (x : ℝ) (hx : penalty c x s t < D^2) :
      |x*(t-s)-mid c s-bias c/x| < D := by
    rcases min_lt_iff.mp hx with h | h
    · nlinarith
    · exact lt_of_pow_lt_pow_left₀ 2 hd.le (by rwa [sq_abs])
  have f := abs_lt.mp (close _ (lt_of_le_of_lt (le_add_of_nonneg_right (penPos _ _ _ _)) bad))
  have g := abs_lt.mp (close _ (lt_of_le_of_lt (le_add_of_nonneg_left (penPos _ _ _ _)) bad))
  have eqn : q*(p*(t-s)-mid c s-bias c/p)-p*(q*(t-s)-mid c s-bias c/q) =
      (p-q)*(mid c s+bias c/q+bias c/p) := by field_simp; ring
  have m0 : log 2/2 ≤ mid c s := le_max_left _ _
  have rhs := mul_le_mul_of_nonneg_left
    (show log 2/4 ≤ mid c s+bias c/q+bias c/p by linarith only [bq,bp,m0])
    (sub_nonneg.mpr hqp)
  linarith only [eqn,far,rhs,mul_lt_mul_of_pos_left f.1 hp,mul_lt_mul_of_pos_left g.2 hq,
    mul_le_mul_of_nonneg_right hq' hd.le,mul_le_mul_of_nonneg_right hp' hd.le]

private def stride (a b : ℝ) := a*log 2/(8*(b+a))

private lemma stridePos (ha : 0 < a) (hb : 0 < b) : 0 < stride a b := by
  have hu := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold stride
  positivity

private lemma distSparse (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    {j k : Fin N} (hjk : j < k) (s t : ℝ) (cl : clear c (b*v)) :
    (stride a b / N * ((k.val-j.val:ℕ):ℝ))^2 ≤
      penalty c (price6 a b v j) s t + penalty c (price6 a b v k) s t := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hd : (0:ℝ) < ((k.val-j.val:ℕ):ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hjk
  have hdn : ((k.val-j.val:ℕ):ℝ) ≤ N := by exact_mod_cast (show k.val-j.val ≤ N by omega)
  have hu := stridePos ha hb
  have hd' : stride a b / N * ((k.val-j.val:ℕ):ℝ) ≤ 1 := by
    calc
      _ ≤ stride a b / N * N := by gcongr
      _ = stride a b := div_mul_cancel₀ _ hn.ne'
      _ ≤ 1 := by
        unfold stride
        rw [div_le_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
          (by norm_num : (0:ℝ)<2)) ha.le]
  obtain ⟨fj,gj⟩ := bounds6 (b:=b) ha hv j
  obtain ⟨fk,gk⟩ := bounds6 (b:=b) ha hv k
  refine incompatible s t (lt_of_lt_of_le (by positivity) fj)
    (lt_of_lt_of_le (by positivity) fk) gj gk (by positivity) hd' (le_of_eq ?_) ?_ (cl _ fj) (cl _ fk)
  · rw [Nat.cast_sub (show j.val ≤ k.val from hjk.le)]
    unfold price6 stride
    field_simp
    ring
  unfold price6
  gcongr
  exact hjk.le

private lemma separate (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (cl : clear c (b*v)) (hnm : (N:ℝ)^2 ≤ m) (s t : Vec m) {j k : Fin N} (hjk : j ≤ k) :
    (stride a b)^2 * ((k.val-j.val:ℕ):ℝ) ≤
      burden c s t (price6 a b v j) + burden c s t (price6 a b v k) := by
  rcases hjk.eq_or_lt with h | h
  · subst k
    rw [Nat.sub_self,Nat.cast_zero,mul_zero]
    exact add_nonneg (sum_nonneg fun _ _ => penPos _ _ _ _)
      (sum_nonneg fun _ _ => penPos _ _ _ _)
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  let d := ((k.val-j.val:ℕ):ℝ)
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast (show 1 ≤ k.val-j.val by omega)
  unfold burden
  rw [← sum_add_distrib]
  calc
    (stride a b)^2*d ≤ (stride a b)^2*d^2 := mul_le_mul_of_nonneg_left
      (by nlinarith) (sq_nonneg _)
    _ = (N:ℝ)^2 * (stride a b / N * d)^2 := by field_simp
    _ ≤ (m:ℝ) * (stride a b / N * d)^2 :=
      mul_le_mul_of_nonneg_right hnm (sq_nonneg _)
    _ = ∑ _ : Fin m, (stride a b / N * d)^2 := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ => distSparse ha hb hv h (s i) (t i) cl

private lemma oneSide {W : Fin N → ℝ} {r c : ℝ} (hg : 0 < γ)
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

theorem dense (c : ℝ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {m N : ℕ} (_ : (N:ℝ)^2 ≤ m) {v : ℝ} (_ : 0 < v) (_ : clear c (b*v))
      (s t : Vec m), ∑ j : Fin N, exp (-γ*burden c s t (price6 a b v j)) ≤ K := by
  classical
  let cc := (stride a b)^2
  let r := exp (-γ*cc/2)
  have hc : 0 < cc := pow_pos (stridePos ha hb) _
  have hr : r < 1 := exp_lt_one_iff.mpr (by nlinarith)
  have hk : 0 < 2/(1-r) := div_pos (by norm_num) (sub_pos.mpr hr)
  refine ⟨2/(1-r),hk,?_⟩
  intro m N hn v hv cl s t
  let W (j : Fin N) := burden c s t (price6 a b v j)
  by_cases ne : (univ : Finset (Fin N)).Nonempty
  · obtain ⟨j,_,hj⟩ := exists_min_image univ W ne
    change ∑ k, exp (-γ*W k) ≤ _
    rw [← sum_filter_add_sum_filter_not univ (fun k => j ≤ k)]
    refine (add_le_add ?_ ?_).trans
      (show 1/(1-r) + 1/(1-r) ≤ 2/(1-r) by exact le_of_eq (by ring))
    · apply oneSide (W:=W) (c:=cc) hg rfl hr _ (fun k => k.val - j.val)
      · intro k _
        exact lt_of_le_of_lt (Nat.sub_le _ _) k.isLt
      · intro k hk l hl hkl
        have hk' := (mem_filter.mp hk).2
        have hl' := (mem_filter.mp hl).2
        dsimp only at hkl
        omega
      · intro k hk
        have h := separate ha hb hv cl hn s t (j:=j) (k:=k) (mem_filter.mp hk).2
        change cc * ((k.val-j.val:ℕ):ℝ) ≤ W j + W k at h
        linarith only [h,hj k (mem_univ k)]
    · apply oneSide (W:=W) (c:=cc) hg rfl hr _ (fun k => j.val - k.val)
      · intro k _
        exact lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
      · intro k hk l hl hkl
        have hk' := (mem_filter.mp hk).2
        have hl' := (mem_filter.mp hl).2
        dsimp only at hkl
        omega
      · intro k hk
        have h := separate ha hb hv cl hn s t (j:=k) (k:=j)
          (le_of_not_ge (mem_filter.mp hk).2)
        change cc * ((j.val-k.val:ℕ):ℝ) ≤ W k + W j at h
        linarith only [h,hj k (mem_univ k)]
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    exact hk.le

#print axioms dense
end ArcCost.Endpoint.MD
end

