import PhysDual
import PhysTilt

/-! The decay summation on the translated lattice of quotas is independent
of the length of the range and of the location of its real center. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 1800000

private lemma sumHalf {N : ℕ} {W : ℕ → ℝ} {r γ : ℝ} (hg : 0 < γ)
    (hr : r = exp (-γ/2)) (hr' : r < 1) (S : Finset ℕ) (d : ℕ → ℕ)
    (hd : ∀ k ∈ S, d k < N) (hi : Set.InjOn d ↑S)
    (hw : ∀ k ∈ S, (d k:ℝ) ≤ 2*W k) :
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


private lemma sumDecay {γ : ℝ} (hg : 0 < γ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (m : ℕ) (z : ℝ),
      ∑ k ∈ range (m+2), exp (-γ*|radius m k-z|) ≤ L := by
  let r := exp (-γ/2)
  have hr : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have hk : 0 < 2/(1-r) := div_pos (by norm_num) (sub_pos.mpr hr)
  refine ⟨2/(1-r),hk,?_⟩
  intro m z
  let W (k : ℕ) := |radius m k-z|
  obtain ⟨j,hj0,hj⟩ := exists_min_image (range (m+2)) W (nonempty_range_iff.mpr (by omega))
  have lower (k : ℕ) (hl : k ∈ range (m+2)) : (k:ℝ)-j ≤ 2*W k ∧ (j:ℝ)-k ≤ 2*W k := by
    have h1 := hj k hl
    have h2 := le_abs_self (radius m j-z)
    have h3 := neg_le_abs (radius m j-z)
    have h4 := le_abs_self (radius m k-z)
    have h5 := neg_le_abs (radius m k-z)
    unfold W radius at *
    constructor <;> linarith only [h1,h2,h3,h4,h5]
  change ∑ k ∈ range (m+2), exp (-γ*W k) ≤ _
  rw [← sum_filter_add_sum_filter_not (range (m+2)) (fun k => j ≤ k)]
  refine (add_le_add ?_ ?_).trans
    (show 1/(1-r) + 1/(1-r) ≤ 2/(1-r) by exact le_of_eq (by ring))
  · apply sumHalf (N:=m+2) (W:=W) hg rfl hr _ (fun k => k - j)
    · intro k hk
      exact lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp (mem_filter.mp hk).1)
    · intro k hk l hl hkl
      have hk' := (mem_filter.mp hk).2
      have hl' := (mem_filter.mp hl).2
      dsimp only at hkl
      omega
    · intro k hk
      rw [Nat.cast_sub (mem_filter.mp hk).2]
      exact (lower k (mem_filter.mp hk).1).1
  · apply sumHalf (N:=m+2) (W:=W) hg rfl hr _ (fun k => j - k)
    · intro k _
      exact lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp hj0)
    · intro k hk l hl hkl
      have hk' := (mem_filter.mp hk).2
      have hl' := (mem_filter.mp hl).2
      dsimp only at hkl
      omega
    · intro k hk
      rw [Nat.cast_sub (le_of_not_ge (mem_filter.mp hk).2)]
      exact (lower k (mem_filter.mp hk).1).2

private lemma massBound {α β δ : ℝ} (hb : 0 < β) (hd : 0 < δ) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ (K : ℕ) (x : ℝ), 1 ≤ x → x ≤ t*m →
      (∑ f ∈ comps m K, exp (charge m K α β x (fun i => (f i).val))) ≤
        C * (2:ℝ)^(m+K) / sqrt m * exp (δ*(x^2/m)) := by
  obtain ⟨t,C,ht,hC,hpoint⟩ := pointTilt (α:=α) (Or.inl hb) hd
  refine ⟨t,C,ht,hC,?_⟩
  filter_upwards [hpoint, eventually_gt_atTop 0] with m hp hm
  intro K x hx hxt
  have hx' := zero_lt_one.trans_le hx
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h := hp K (x/m) (by positivity) ((div_le_iff₀ hm').mpr hxt)
  unfold charge
  simp only [sub_eq_add_neg, exp_add, ← sum_mul]
  refine (mul_le_mul_of_nonneg_right h (exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← exp_add]
  unfold varPay
  congr 2
  field_simp
  ring

private lemma terminalIdentity (m K : ℕ) (c R η δ z x : ℝ) :
    (2:ℝ)^(m+K) * exp (δ*(x^2/m)) =
    2 * exp (m*log 4-rate6 c*x+(R+δ)*(x^2/m)) * exp (-η*|radius m K-z|) *
      exp (terminal m K c R η z x) := by
  have hp : (2:ℝ)^(m+K) = exp (((m:ℝ)+K)*log 2) := by
    rw [← Nat.cast_add, exp_nat_mul, exp_log (by norm_num)]
  have hl : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  have he : (2:ℝ) = exp (log 2) := (exp_log (by norm_num)).symm
  rw [hp, hl]
  conv_rhs => lhs; lhs; lhs; rw [he]
  simp only [← exp_add]
  unfold terminal radius
  congr 1
  ring

private lemma envelope {m : ℕ} (K : ℕ) {c D ε J x R η z α β α' β' : ℝ}
    (h : dominates m c D ε J x R η z α β α' β') :
    ((keep m K c D ε J x).card : ℝ) * exp (terminal m K c R η z x) ≤
      ((comps m K).card : ℝ) +
        (∑ f ∈ comps m K, exp (charge m K α β x (fun i => (f i).val))) +
        (∑ f ∈ comps m K, exp (charge m K α' β' x (fun i => (f i).val))) := by
  let w (f : Fin m → Fin (K+1)) :=
    1 + exp (charge m K α β x (fun i => (f i).val)) +
      exp (charge m K α' β' x (fun i => (f i).val))
  calc
    _ ≤ ∑ f ∈ keep m K c D ε J x, w f := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro f hf
      unfold w
      rcases h K f hf with h | h | h
      · exact (exp_le_one_iff.mpr h).trans
          ((le_add_of_nonneg_right (exp_nonneg _)).trans (le_add_of_nonneg_right (exp_nonneg _)))
      · exact (exp_le_exp.mpr h).trans
          ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (exp_nonneg _)))
      · exact (exp_le_exp.mpr h).trans (le_add_of_nonneg_left (by positivity))
    _ ≤ ∑ f ∈ comps m K, w f := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by unfold w; positivity)
    _ = _ := by
      unfold w
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]

/-- A dual inequality for the retained compositions implies a single
   uniform bound, even when the lattice center depends on m and x. -/
theorem sumBound {α β α' β' η δ : ℝ} (hb : 0 < β) (hb' : 0 < β')
    (he : 0 < η) (hd : 0 < δ) : sumLaw α β α' β' η δ := by
  obtain ⟨t,C,ht,hC,hp⟩ := massBound (α:=α) hb hd
  obtain ⟨t',C',ht',hC',hp'⟩ := massBound (α:=α') hb' hd
  obtain ⟨L,hL,hdec⟩ := sumDecay he
  let B := 2+C+C'
  have hB : 0 < B := by unfold B; positivity
  refine ⟨min t t',2*B*L,by positivity,by positivity,?_⟩
  filter_upwards [hp,hp',eventually_gt_atTop 0] with m h h' hm
  intro x hx hxt c D ε J R z hkeep
  have hxt1 : x ≤ t*m := hxt.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hxt2 : x ≤ t'*m := hxt.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  let A := exp (m*log 4-rate6 c*x+(R+δ)*(x^2/m))
  have ha : 0 < A := exp_pos _
  have single (K : ℕ) : ((keep m K c D ε J x).card : ℝ) ≤
      2*B/sqrt m * A * exp (-η*|radius m K-z|) := by
    have flat : ((comps m K).card : ℝ) ≤ 2 * (2:ℝ)^(m+K) / sqrt m * exp (δ*(x^2/m)) :=
      (sharpComps m K hm).trans (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))
    apply le_of_mul_le_mul_right _ (exp_pos (terminal m K c R η z x))
    calc
      _ ≤ _ := envelope K hkeep
      _ ≤ _ := add_le_add (add_le_add flat (h K x hx hxt1)) (h' K x hx hxt2)
      _ = B / sqrt m * ((2:ℝ)^(m+K) * exp (δ*(x^2/m))) := by unfold B; ring
      _ = _ := by rw [terminalIdentity m K c R η δ z x]; unfold A; ring
  calc
    _ ≤ (2*B/sqrt m * A) * ∑ K ∈ range (m+2), exp (-η*|radius m K-z|) := by
      rw [mul_sum]
      exact sum_le_sum fun K _ => single K
    _ ≤ (2*B/sqrt m * A) * L :=
      mul_le_mul_of_nonneg_left (hdec m z) (by positivity)
    _ = _ := by unfold A; ring

#print axioms sumBound

end ArcCost.Endpoint.MD
end
