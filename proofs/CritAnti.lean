import CritCommon

/-! Uniform anti-concentration for a real-valued sum, without a lattice
assumption on the residual atoms.  We simultaneously bound the convolution
of m weighted draws and k fair two-atom draws. -/

open Real Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 1200000

/-- A weighted RMS estimate. Two distinguished atoms of weight 1/16 each
suffice to gain 1/32 of a unit of effective length at every step. -/
private lemma critRMS {W t : ℝ} (hl : 1/8 ≤ W) (hu : W ≤ 2) (ht : 1 ≤ t) :
    (W-1/8) / sqrt t + (1/8) / sqrt (t+1) ≤ W / sqrt (t+1/32) := by
  have hp : 0 < W := by linarith
  have ht' : 0 < t := by linarith
  have ha : 0 ≤ W-1/8 := by linarith
  have haux : (W-1/8) / t + (1/8) / (t+1) ≤ W / (t+1/32) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hu ht'.le]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ ≤ W * ((W-1/8) / sqrt t ^ 2 + (1/8) / sqrt (t+1) ^ 2) := by
      have he : 0 ≤ (W-1/8) * (1/8) * (1 / sqrt t - 1 / sqrt (t+1))^2 := by
        positivity
      apply sub_nonneg.mp
      convert he using 1
      ring
    _ = W * ((W-1/8) / t + (1/8) / (t+1)) := by
      rw [sq_sqrt ht'.le, sq_sqrt (by positivity)]
    _ ≤ W * (W / (t+1/32)) := mul_le_mul_of_nonneg_left haux hp.le
    _ = _ := by rw [div_pow, sq_sqrt (by positivity)]; ring

/-- Uniform atom bound for unnormalized fair draws, including k=0. -/
private lemma critBinom (k i : ℕ) :
    (k.choose i : ℝ) ≤ 4 * (2:ℝ)^k / sqrt ((k:ℝ)+1) := by
  let n := (k+1)/2
  have ht : k ≤ 2*n := by unfold n; omega
  have he : 2*n ≤ k+1 := by unfold n; omega
  have hb : (k.choose i : ℝ) ≤ n.centralBinom := by
    exact_mod_cast (Nat.choose_le_choose i ht).trans (Nat.choose_le_centralBinom i n)
  have hm : (k:ℝ)+1 ≤ 4*((n:ℝ)+1) := by
    exact_mod_cast (show k+1 ≤ 4*(n+1) by omega)
  have hw : (4:ℝ)^n ≤ 2^(k+1) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) he
  rw [le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq_sqrt (by positivity)]
  calc
    _ ≤ (n.centralBinom:ℝ)^2 * (4*((n:ℝ)+1)) := by gcongr
    _ = 4*(((n:ℝ)+1)*(n.centralBinom:ℝ)^2) := by ring
    _ ≤ 4*((4:ℝ)^n)^2 := by gcongr; exact centerEstimate n
    _ ≤ 4*((2:ℝ)^(k+1))^2 := by gcongr
    _ = _ := by rw [pow_succ]; ring

/- The two half-lattices below use the same geometric series device as
   PhysSum, with an arbitrary spacing d ≥ 1. -/
private lemma critTail {N : ℕ} {W : ℕ → ℝ} (S : Finset ℕ) (d : ℕ → ℕ)
    (hd : ∀ k ∈ S, d k < N) (hi : Set.InjOn d ↑S)
    (hw : ∀ k ∈ S, (d k:ℝ) ≤ 2*W k) :
    ∑ k ∈ S, exp (-W k/2) ≤ 1/(1-exp (-1/4)) := by
  let r := exp (-1/4)
  have hr : r < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hr0 : 0 < r := exp_pos _
  have hsub : S.image d ⊆ range N := by
    intro i hii
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hii
    exact mem_range.mpr (hd k hk)
  calc
    _ ≤ ∑ k ∈ S, r^(d k) := by
      apply sum_le_sum
      intro k hk
      unfold r
      rw [← exp_nat_mul, exp_le_exp]
      linarith only [hw k hk]
    _ = ∑ i ∈ S.image d, r^i := (sum_image hi).symm
    _ ≤ ∑ i ∈ range N, r^i := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity)
    _ ≤ 1/(1-r) := by
      apply (le_div_iff₀ (by linarith : 0 < 1-r)).mpr
      linarith [geom_sum_mul r N, pow_pos hr0 N]

private lemma critLattice (k : ℕ) (d x : ℝ) (hd : 1 ≤ d) :
    ∑ i ∈ range (k+1), exp (-|x+(i:ℝ)*d|/2) ≤ 2/(1-exp (-1/4)) := by
  let W (i : ℕ) := |x+(i:ℝ)*d|
  obtain ⟨j,hj0,hj⟩ := exists_min_image (range (k+1)) W (nonempty_range_iff.mpr (by omega))
  have lower (i : ℕ) (hi : i ∈ range (k+1)) :
      (i:ℝ)-j ≤ 2*W i ∧ (j:ℝ)-i ≤ 2*W i := by
    have h1 := hj i hi
    have h2 := le_abs_self (x+(j:ℝ)*d)
    have h3 := neg_le_abs (x+(j:ℝ)*d)
    have h4 := le_abs_self (x+(i:ℝ)*d)
    have h5 := neg_le_abs (x+(i:ℝ)*d)
    have h6 := abs_nonneg (x+(i:ℝ)*d)
    unfold W at h1 ⊢
    constructor
    · rcases le_total (i:ℝ) (j:ℝ) with he|he
      · linarith only [he, h6]
      · linarith only [h1,h3,h4,mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr he)]
    · rcases le_total (j:ℝ) (i:ℝ) with he|he
      · linarith only [he, h6]
      · linarith only [h1,h2,h5,mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr he)]
  change ∑ i ∈ range (k+1), exp (-W i/2) ≤ _
  rw [← sum_filter_add_sum_filter_not (range (k+1)) (fun i => j ≤ i)]
  let B := 1/(1-exp (-1/4))
  refine (add_le_add ?_ ?_).trans
    (show B+B ≤ 2/(1-exp (-1/4)) by unfold B; exact le_of_eq (by ring))
  · apply critTail (N:=k+1) (W:=W) _ (fun i => i - j)
    · intro i hi
      exact lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp (mem_filter.mp hi).1)
    · intro i hi l hl hil
      have hi' := (mem_filter.mp hi).2
      have hl' := (mem_filter.mp hl).2
      dsimp only at hil
      omega
    · intro i hi
      rw [Nat.cast_sub (mem_filter.mp hi).2]
      exact (lower i (mem_filter.mp hi).1).1
  · apply critTail (N:=k+1) (W:=W) _ (fun i => j - i)
    · intro i _
      exact lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp hj0)
    · intro i hi l hl hil
      have hi' := (mem_filter.mp hi).2
      have hl' := (mem_filter.mp hl).2
      dsimp only at hil
      omega
    · intro i hi
      rw [Nat.cast_sub (le_of_not_ge (mem_filter.mp hi).2)]
      exact (lower i (mem_filter.mp hi).1).2

/-- Fair-draw convolution without the normalizing power of 2. -/
private def critFair (k : ℕ) (d x : ℝ) : ℝ :=
  ∑ i ∈ range (k+1), (k.choose i:ℝ) * exp (-|x+(i:ℝ)*d|/2)

private lemma critFairStep (k : ℕ) (d x : ℝ) :
    critFair (k+1) d x = critFair k d (x+d) + critFair k d x := by
  let F (i : ℕ) := exp (-|x+(i:ℝ)*d|/2)
  have eq : critFair k d (x+d) = ∑ i ∈ range (k+1), (k.choose i:ℝ) * F (i+1) := by
    apply sum_congr rfl
    intro i _
    unfold F
    rw [Nat.cast_succ, show x+d+(i:ℝ)*d = x+((i:ℝ)+1)*d by ring]
  have ep : critFair k d x = ∑ i ∈ range (k+1+1), (k.choose i:ℝ) * F i := by
    rw [sum_range_succ]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    rfl
  rw [eq, ep]
  change (∑ i ∈ range (k+1+1), ((k+1).choose i:ℝ) * F i) = _
  rw [sum_range_succ', sum_range_succ' (fun i => (k.choose i:ℝ) * F i)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right]
  ring

private def critConstant : ℝ := 4 * (2/(1-exp (-1/4)))

private lemma critConstant_pos : 0 < critConstant := by
  have h : 0 < 1-exp (-1/4) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  unfold critConstant
  positivity

private lemma critFairBound (k : ℕ) (d x : ℝ) (hd : 1 ≤ d) :
    critFair k d x ≤ critConstant * 2^k / sqrt ((k:ℝ)+1) := by
  calc
    _ ≤ (4 * (2:ℝ)^k / sqrt ((k:ℝ)+1)) *
        ∑ i ∈ range (k+1), exp (-|x+(i:ℝ)*d|/2) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (critBinom k i) (exp_nonneg _)
    _ ≤ (4 * (2:ℝ)^k / sqrt ((k:ℝ)+1)) * (2/(1-exp (-1/4))) :=
      mul_le_mul_of_nonneg_left (critLattice k d x hd) (by positivity)
    _ = _ := by unfold critConstant; ring

private def critConv {n : ℕ} (w g : Fin (n+2) → ℝ) (m k : ℕ) (x : ℝ) :=
  ∑ f : Fin m → Fin (n+2), (∏ i, w (f i)) *
    critFair k (g 0-g 1) (x+∑ i, g (f i))

private lemma critConvStep {n : ℕ} (w g : Fin (n+2) → ℝ) (m k : ℕ) (x : ℝ) :
    critConv w g (m+1) k x = ∑ i, w i * critConv w g m k (x+g i) := by
  unfold critConv
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Fin (n+2))).sum_comp,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  rw [mul_assoc, ← add_assoc]

private lemma critConvFair {n : ℕ} (w g : Fin (n+2) → ℝ) (m k : ℕ) (x : ℝ) :
    critConv w g m k (x+g 0) + critConv w g m k (x+g 1) =
    critConv w g m (k+1) (x+g 1) := by
  unfold critConv
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  rw [← mul_add, critFairStep]
  have hx (s : ℝ) : x+g 1+s+(g 0-g 1) = x+g 0+s := by ring
  rw [hx]

private def critResid {n : ℕ} (w : Fin (n+2) → ℝ) (i : Fin (n+2)) :=
  w i - (if i = 0 then 1/16 else 0) - (if i = 1 then 1/16 else 0)

private lemma critSplit {n : ℕ} (w F : Fin (n+2) → ℝ) :
    (∑ i, w i * F i) = (∑ i, critResid w i * F i) + (1/16)*(F 0 + F 1) := by
  simp only [critResid, sub_mul, ite_mul, zero_mul, sum_sub_distrib,
    sum_ite_eq', mem_univ, ite_true]
  ring

private lemma critResidPos {n : ℕ} {w : Fin (n+2) → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h0 : 1/16 ≤ w 0) (h1 : 1/16 ≤ w 1) (i : Fin (n+2)) :
    0 ≤ critResid w i := by
  by_cases hi : i = 0
  · subst i
    simpa [critResid] using h0
  by_cases hi' : i = 1
  · subst i
    simpa [critResid, hi] using h1
  simp [critResid, hi, hi', hw]

/-- Every fair draw contributes one unit to the effective length.
Every draw with two distinguished atoms contributes at least 1/32.
The factor on the right is the exact unnormalized total mass. -/
private lemma critConvBound {n : ℕ} (w g : Fin (n+2) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h0 : 1/16 ≤ w 0) (h1 : 1/16 ≤ w 1)
    (hu : (∑ i, w i) ≤ 2) (hg : 1 ≤ g 0-g 1) (m k : ℕ) (x : ℝ) :
    critConv w g m k x ≤
      critConstant * 2^k * (∑ i, w i)^m / sqrt ((k:ℝ)+1+(m:ℝ)/32) := by
  let W := ∑ i, w i
  have hv := critResidPos hw h0 h1
  have hvW : ∑ i, critResid w i = W-1/8 := by
    have e := critSplit w (fun _ => 1)
    simp only [mul_one] at e
    unfold W
    linarith only [e]
  have hl : 1/8 ≤ W := sub_nonneg.mp (hvW ▸ sum_nonneg (fun i _ => hv i))
  have hp : 0 < W := by linarith
  induction m generalizing k x with
  | zero =>
    simpa [critConv, Fintype.sum_unique] using critFairBound k (g 0-g 1) x hg
  | succ m ih =>
    let t := (k:ℝ)+1+(m:ℝ)/32
    let B := critConstant * 2^k * W^m
    have hB : 0 < B := by
      have := critConstant_pos
      unfold B
      positivity
    have ht : 1 ≤ t := by unfold t; linarith [Nat.cast_nonneg (α:=ℝ) k, Nat.cast_nonneg (α:=ℝ) m]
    have hres : (∑ i, critResid w i * critConv w g m k (x+g i)) ≤
        (W-1/8)*(B/sqrt t) := by
      rw [← hvW, sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih k (x+g i)) (hv i)
    have hfair : critConv w g m (k+1) (x+g 1) ≤ 2*B/sqrt (t+1) := by
      refine (ih (k+1) (x+g 1)).trans_eq ?_
      unfold B t W
      rw [Nat.cast_succ, pow_succ]
      congr 1 <;> ring_nf
    rw [critConvStep, critSplit, critConvFair]
    calc
      _ ≤ (W-1/8)*(B/sqrt t) + (1/16)*(2*B/sqrt (t+1)) :=
        add_le_add hres (mul_le_mul_of_nonneg_left hfair (by norm_num))
      _ = B*((W-1/8)/sqrt t + (1/8)/sqrt (t+1)) := by ring
      _ ≤ B*(W/sqrt (t+1/32)) :=
        mul_le_mul_of_nonneg_left (critRMS hl hu ht) hB.le
      _ = _ := by
        unfold B t W
        rw [Nat.cast_succ, pow_succ]
        rw [show (k:ℝ)+1+((m:ℝ)+1)/32 = (k:ℝ)+1+(m:ℝ)/32+1/32 by ring]
        ring

/-- Uniform exponential small-ball kernel estimate.  The arbitrary shift
and all scores outside the two distinguished atoms are unrestricted. -/
theorem critAnti : ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 0 < m →
    ∀ (w g : Fin (n+2) → ℝ) (a : ℝ),
    (∀ i, 0 ≤ w i) → 1/16 ≤ w 0 → 1/16 ≤ w 1 → (∑ i, w i) ≤ 2 →
    1 ≤ g 0 - g 1 →
    (∑ f : Fin m → Fin (n+2), (∏ i, w (f i)) * exp (-|a + ∑ i, g (f i)|/2)) ≤
    C / sqrt m * (∑ i, w i)^m := by
  have hc := critConstant_pos
  refine ⟨critConstant * sqrt 32, by positivity, ?_⟩
  intro m n hm w g a hw h0 h1 hu hg
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hw' : 0 ≤ ∑ i, w i := sum_nonneg (fun i _ => hw i)
  have h := critConvBound w g hw h0 h1 hu hg m 0 a
  simp only [critConv, critFair, zero_add, sum_range_one, Nat.choose_zero_right,
    Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, one_mul, pow_zero, mul_one] at h
  refine h.trans ?_
  calc
    _ ≤ critConstant * (∑ i, w i)^m / sqrt ((m:ℝ)/32) := by
      gcongr
      linarith
    _ = _ := by rw [sqrt_div hp.le, div_div_eq_mul_div]; ring

#print axioms critAnti

end ArcCost.Endpoint.MD
end
