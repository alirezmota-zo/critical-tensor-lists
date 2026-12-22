import WideDefs

/-! Conditional exponential moment for geometric occupancies at one exact total. -/
open Real Finset
noncomputable section
namespace ArcCost.Endpoint.Wide
set_option maxHeartbeats 1500000

/- Working with a finite alphabet avoids any probabilistic limit. The missing
   tail of the fourth-order majorant has an explicitly nonnegative residual. -/
private def residual (s z : ℝ) : ℝ :=
  2 - s * (2*z^2 + 4*z + 6) + s^2 * (z^4 + 4*z^3 + 18*z^2 + 52*z + 75)

private lemma residual_nonneg (s : ℝ) (n : ℕ) : 0 ≤ residual s n := by
  have h : residual s n =
      (1 - s*((n:ℝ)^2 + 2*n + 3))^2 + 1 + s^2 * (8*(n:ℝ)^2 + 40*n + 66) := by
    unfold residual
    ring
  rw [h]
  positivity

private lemma weightedBound (s : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (1/2:ℝ)^j * (1 - s*(j:ℝ)^2 + s^2*((j:ℝ)^2)^2/2) =
      2 - 6*s + 75*s^2 - (1/2:ℝ)^n * residual s n := by
  induction n with
  | zero => simp [residual]; ring
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, pow_succ (1/2:ℝ)]
    unfold residual
    ring

private lemma negQuadratic {z : ℝ} (hz : 0 ≤ z) : exp (-z) ≤ 1 - z + z^2/2 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hp : 0 ≤ 1 - z + z^2/2 := by nlinarith [sq_nonneg (1-z)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg hz) hp)
  linarith only [show 0 ≤ z^4 by positivity]

private lemma oneTilt {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    ∑ j ∈ range n, (1/2:ℝ)^j * exp (2*θ*(3-(j:ℝ)^2)) ≤ 2 * exp (150*θ^2) := by
  calc
    _ ≤ (∑ j ∈ range n, (1/2:ℝ)^j * (1 - (2*θ)*(j:ℝ)^2 +
        (2*θ)^2*((j:ℝ)^2)^2/2)) * exp (6*θ) := by
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      rw [show 2*θ*(3-(j:ℝ)^2) = -(2*θ*(j:ℝ)^2) + 6*θ by ring, exp_add,
        ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [mul_pow] using negQuadratic (show 0 ≤ 2*θ*(j:ℝ)^2 by positivity)
    _ ≤ (2 - 6*(2*θ) + 75*(2*θ)^2) * exp (6*θ) := by
      rw [weightedBound]
      exact mul_le_mul_of_nonneg_right (sub_le_self _
        (mul_nonneg (by positivity) (residual_nonneg _ _))) (exp_nonneg _)
    _ = 2 * ((150*θ^2 - 6*θ) + 1) * exp (6*θ) := by ring
    _ ≤ 2 * exp (150*θ^2 - 6*θ) * exp (6*θ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num)) (exp_nonneg _)
    _ = _ := by rw [mul_assoc, ← exp_add, sub_add_cancel]

private def mass {n K : ℕ} (g : Fin n → Fin (K+1)) : ℕ := ∑ i, (g i).val

private def score {n K : ℕ} (g : Fin n → Fin (K+1)) : ℝ :=
  3*n - Q (fun i => (g i).val)

private lemma blockMoment (n K : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∑ g : Fin n → Fin (K+1), (1/2:ℝ)^(mass g) * exp (2*θ*score g) ≤
      2^n * exp (150*n*θ^2) := by
  let w (_ : Fin n) (j : Fin (K+1)) :=
    (1/2:ℝ)^j.val * exp (2*θ*(3-(j.val:ℝ)^2))
  have hw (i : Fin n) : ∑ j, w i j ≤ 2 * exp (150*θ^2) := by
    unfold w
    rw [Fin.sum_univ_eq_sum_range (fun j => (1/2:ℝ)^j * exp (2*θ*(3-(j:ℝ)^2)))]
    exact oneTilt hθ (K+1)
  calc
    _ = ∑ g : Fin n → Fin (K+1), ∏ i, w i (g i) := by
      apply sum_congr rfl
      intro g _
      unfold w mass score Q
      rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← exp_sum, ← mul_sum, sum_sub_distrib,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (n:ℝ)]
    _ = ∏ i, ∑ j, w i j := (Fintype.prod_sum w).symm
    _ ≤ ∏ _ : Fin n, 2 * exp (150*θ^2) := prod_le_prod₀
      (fun _ _ => sum_nonneg fun _ _ => by unfold w; positivity) (fun i _ => hw i)
    _ = _ := by
      rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← exp_nat_mul]
      congr 2
      ring

/-- Fixing one block leaves a composition on the complement. This bounds
the fiber without any extra factor for the values in the fixed block. -/
private lemma fiberBound {m n b K : ℕ} (hb : 0 < b)
    (L : (Fin m → Fin (K+1)) → Fin n → Fin (K+1))
    (R : (Fin m → Fin (K+1)) → Fin b → Fin (K+1))
    (ht : ∀ f, mass f = mass (L f) + mass (R f))
    (hi : ∀ f g, L f = L g → R f = R g → f = g) (g : Fin n → Fin (K+1)) :
    (((comps m K).filter (fun f => L f = g)).card : ℝ) ≤
      2 * (2:ℝ)^(b+K) / sqrt b * (1/2)^mass g := by
  let T := (comps m K).filter (fun f => L f = g)
  change (T.card : ℝ) ≤ _
  by_cases hn : T.Nonempty
  · have hsum (f : ↥T) : mass g + mass (R f.val) = K := by
      obtain ⟨hc, hg⟩ := mem_filter.mp f.property
      rw [← hg, ← ht]
      exact (mem_filter.mp hc).2
    have hs (f : ↥T) : mass (R f.val) = K - mass g := by
      have := hsum f
      omega
    have hlt (f : ↥T) (i : Fin b) : (R f.val i).val < K - mass g + 1 := by
      have hj : (R f.val i).val ≤ mass (R f.val) :=
        single_le_sum (f := fun j => (R f.val j).val) (fun _ _ => Nat.zero_le _) (mem_univ i)
      exact Nat.lt_succ_of_le (hj.trans_eq (hs f))
    let enc : ↥T → ↥(comps b (K - mass g)) := fun f =>
      ⟨fun i => ⟨(R f.val i).val, hlt f i⟩, mem_filter.mpr ⟨mem_univ _, hs f⟩⟩
    have hinj : Function.Injective enc := by
      intro f h he
      apply Subtype.ext
      apply hi
      · exact (mem_filter.mp f.property).2.trans (mem_filter.mp h.property).2.symm
      · funext i
        have hv := congrArg Fin.val (congrFun (congrArg Subtype.val he) i)
        exact Fin.ext hv
    have hcard := Fintype.card_le_of_injective enc hinj
    rw [Fintype.card_coe, Fintype.card_coe] at hcard
    obtain ⟨f, hf⟩ := hn
    have hkm : K - mass g + mass g = K := by
      have := hsum ⟨f,hf⟩
      omega
    have hp : (2:ℝ)^(b+K) = 2^(b+(K-mass g)) * 2^mass g := by
      rw [← pow_add, add_assoc, hkm]
    calc
      _ ≤ ((comps b (K - mass g)).card : ℝ) := by exact_mod_cast hcard
      _ ≤ 2 * (2:ℝ)^(b+(K-mass g)) / sqrt b := sharpComps b _ hb
      _ = _ := by
        rw [hp, one_div, inv_pow]
        field_simp
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    positivity

private lemma conditioned {m n b K : ℕ} (hm : m = n+b) (hb : 0 < b) (hmb : m ≤ 4*b)
    (L : (Fin m → Fin (K+1)) → Fin n → Fin (K+1))
    (R : (Fin m → Fin (K+1)) → Fin b → Fin (K+1))
    (ht : ∀ f, mass f = mass (L f) + mass (R f))
    (hi : ∀ f g, L f = L g → R f = R g → f = g) {θ : ℝ} (hθ : 0 < θ) :
    (∑ f ∈ comps m K, exp (2*θ*score (L f))) ≤
      4 * (2:ℝ)^(m+K) / sqrt m * exp (150*m*θ^2) := by
  have hm0 : 0 < m := by omega
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
  have hs : sqrt m ≤ 2 * sqrt b := by
    rw [sqrt_le_iff, mul_pow, sq_sqrt (by positivity)]
    exact ⟨by positivity, by norm_num; exact_mod_cast hmb⟩
  calc
    _ = ∑ g : Fin n → Fin (K+1),
          ∑ f ∈ (comps m K).filter (fun f => L f = g), exp (2*θ*score (L f)) :=
      (sum_fiberwise (comps m K) L (fun f => exp (2*θ*score (L f)))).symm
    _ ≤ (2 * (2:ℝ)^(b+K) / sqrt b) *
        ∑ g : Fin n → Fin (K+1), (1/2:ℝ)^mass g * exp (2*θ*score g) := by
      rw [mul_sum]
      apply sum_le_sum
      intro g _
      calc
        _ = ∑ _f ∈ (comps m K).filter (fun f => L f = g), exp (2*θ*score g) := by
          apply sum_congr rfl
          intro f hf
          rw [(mem_filter.mp hf).2]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (fiberBound hb L R ht hi g) (exp_nonneg _)
    _ ≤ (2 * (2:ℝ)^(b+K) / sqrt b) * (2^n * exp (150*n*θ^2)) :=
      mul_le_mul_of_nonneg_left (blockMoment n K hθ) (by positivity)
    _ = 2 * (2:ℝ)^(m+K) / sqrt b * exp (150*n*θ^2) := by
      rw [show m+K = b+K+n by omega, pow_add (2:ℝ) (b+K)]
      ring
    _ ≤ _ := by
      apply mul_le_mul _ (exp_le_exp.mpr (by gcongr)) (exp_nonneg _) (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hs
        (show 0 ≤ 2 * (2:ℝ)^(m+K) by positivity)]

private lemma splitExp (x y : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    exp (θ * max 0 (x+y)) ≤ 1 + exp (2*θ*x) + exp (2*θ*y) := by
  by_cases h : x+y ≤ 0
  · rw [max_eq_left h, mul_zero, exp_zero]
    linarith only [exp_pos (2*θ*x), exp_pos (2*θ*y)]
  rw [max_eq_right (le_of_not_ge h)]
  rcases le_total x y with hxy | hyx
  · have he : θ*(x+y) ≤ 2*θ*y := by nlinarith
    linarith only [exp_le_exp.mpr he, exp_pos (2*θ*x)]
  · have he : θ*(x+y) ≤ 2*θ*x := by nlinarith
    linarith only [exp_le_exp.mpr he, exp_pos (2*θ*y)]

/-- At each exact total, the exponential tilt of the positive part of the
square-score deficit retains the inverse square-root factor. -/
theorem pointTilt {m K : ℕ} (hm : 2 ≤ m) {θ : ℝ} (hθ : 0 < θ) :
    (∑ f ∈ comps m K, exp (θ * max 0 (3*m-Q (fun i => (f i).val)))) ≤
      32 * (2:ℝ)^(m+K) / sqrt m * exp (150*m*θ^2) := by
  obtain ⟨n,b,hn,hb,h1,h2,rfl⟩ :
      ∃ n b : ℕ, 0 < n ∧ 0 < b ∧ n+b ≤ 4*b ∧ n+b ≤ 4*n ∧ m = n+b :=
    ⟨m/2, m-m/2, by omega, by omega, by omega, by omega, by omega⟩
  let L (f : Fin (n+b) → Fin (K+1)) (i : Fin n) := f (Fin.castAdd b i)
  let R (f : Fin (n+b) → Fin (K+1)) (i : Fin b) := f (Fin.natAdd n i)
  have ht (f : Fin (n+b) → Fin (K+1)) : mass f = mass (L f) + mass (R f) :=
    Fin.sum_univ_add (fun i => (f i).val)
  have hi (f g : Fin (n+b) → Fin (K+1)) (hl : L f = L g) (hr : R f = R g) : f = g := by
    have ha (p : Fin (n+b) → Fin (K+1)) : Fin.append (L p) (R p) = p :=
      Fin.append_castAdd_natAdd
    exact (ha f).symm.trans ((congrArg₂ Fin.append hl hr).trans (ha g))
  have hq (f : Fin (n+b) → Fin (K+1)) : score f = score (L f) + score (R f) := by
    unfold score Q L R
    rw [Fin.sum_univ_add, Nat.cast_add]
    ring
  have left := conditioned rfl hb h1 L R ht hi hθ
  have right := conditioned (Nat.add_comm n b) hn h2 R L
    (fun f => (ht f).trans (Nat.add_comm _ _)) (fun f g r l => hi f g l r) hθ
  have flat : (∑ _f ∈ comps (n+b) K, (1:ℝ)) ≤
      2 * (2:ℝ)^(n+b+K) / sqrt (n+b : ℕ) * exp (150*(n+b : ℕ)*θ^2) := by
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact (sharpComps (n+b) K (by omega)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))
  calc
    _ ≤ ∑ f ∈ comps (n+b) K,
        (1 + exp (2*θ*score (L f)) + exp (2*θ*score (R f))) := by
      apply sum_le_sum
      intro f _
      change exp (θ * max 0 (score f)) ≤ _
      rw [hq f]
      exact splitExp _ _ hθ
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib]
      have hpos : 0 ≤ (2:ℝ)^(n+b+K) / sqrt (n+b : ℕ) * exp (150*(n+b : ℕ)*θ^2) :=
        by positivity
      refine (add_le_add (add_le_add flat left) right).trans ?_
      simp only [div_eq_mul_inv] at hpos ⊢
      linarith only [hpos]

#print axioms pointTilt

end ArcCost.Endpoint.Wide
end
