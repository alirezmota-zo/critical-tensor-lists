import EndpointLower
import EndpointUpper

/-! Joint covering estimate for a log-count specified by its extremal property.
The endpoint function h may be extended linearly outside [0,Z]. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1800000

variable {Z a A x ε : ℝ} {h : ℝ → ℝ} {N : ℕ → ℝ → ℝ}

/-- N is the natural log of the least number of boxes for each positive cap. -/
structure LogCount (Z : ℝ) (h : ℝ → ℝ) (N : ℕ → ℝ → ℝ) : Prop where
  attained : ∀ n : ℕ, 0 < n → ∀ x, ∃ (L : Type) (_ : Fintype L),
    Nonempty (Cover n L Z (cap x) h) ∧ N n (cap x) = log (Fintype.card L)
  least : ∀ n : ℕ, 0 < n → ∀ x, ∀ (L : Type) [Fintype L],
    Cover n L Z (cap x) h → N n (cap x) ≤ log (Fintype.card L)

lemma entropy_pos (ha : 0 < a) : 0 < entropy a := by
  have h₁ : 0 < log (1+a) := log_pos (by linarith)
  have h₂ : log a < log (1+a) := log_lt_log ha (by linarith)
  unfold entropy
  linarith only [h₂,div_pos h₁ ha]

lemma scaleBound (ha : 0 < a) (hA : 0 < A) (hx : 0 ≤ x)
    {n : ℕ} (hn : 0 < n) :
    (scales Z A x ⌈(n:ℝ)/a⌉₊ : ℝ)+1 ≤
      ((|log Z|+1/a+2)/A+3)*n*exp x := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx' : 1 ≤ exp x := one_le_exp_iff.mpr hx
  have hnx : (n:ℝ) ≤ n*exp x := le_mul_of_one_le_right (by positivity) hx'
  have hex : exp x ≤ n*exp x := le_mul_of_one_le_left (exp_pos _).le hn'
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)/a by positivity)
  have h₂ : |log Z| + (⌈(n:ℝ)/a⌉₊:ℝ) + exp x ≤ (|log Z|+1/a+2)*(n*exp x) := by
    have h₃ := le_mul_of_one_le_right (abs_nonneg (log Z)) (hn'.trans hnx)
    have h₄ := div_le_div_of_nonneg_right hnx ha.le
    simp only [div_eq_mul_inv] at h₄ h₁ ⊢
    linarith only [h₃,h₄,h₁,hex,hn',hnx]
  unfold scales
  push_cast
  have ht := Nat.ceil_lt_add_one (show 0 ≤
    (|log Z|+(⌈(n:ℝ)/a⌉₊:ℝ)+exp x)/A by positivity)
  have hl := div_le_div_of_nonneg_right h₂ hA.le
  simp only [div_eq_mul_inv] at ht hl ⊢
  linarith only [ht,hl,hn',hnx]

lemma indexBound (Z : ℝ) (ha : 0 < a) (hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 ≤ x →
      log (Fintype.card (Index n ⌈(n:ℝ)/a⌉₊ Z A x)) ≤ (n:ℝ)*(entropy a+ε)+x := by
  let D := (|log Z| + 1/a + 2)/A+3
  have hD : 0 < D := by unfold D; positivity
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)*(ε/2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  filter_upwards [eventually_gt_atTop 0,hlim.eventually
    (eventually_ge_atTop (log D+log (1+a)-log (ε/2)))] with n hn hlarge
  intro x hx
  let K := ⌈(n:ℝ)/a⌉₊
  let C := (n:ℝ)*entropy a + log (1+a)
  have hC : 1 ≤ exp C := one_le_exp_iff.mpr
    (add_nonneg (mul_nonneg (by positivity) (entropy_pos ha).le) (log_nonneg (by linarith)))
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have hbd : (Fintype.card (Index n K Z A x):ℝ) ≤ D*n*exp x*exp C := by
    unfold Index
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_right (scaleBound (Z:=Z) ha hA hx hn)
      (exp_pos C).le)
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (compCount ha n) (by positivity)) hC
  have hcard : (0:ℝ) < Fintype.card (Index n K Z A x) := by
    unfold Index
    rw [Fintype.card_option]
    positivity
  have hl := log_le_log hcard hbd
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul hD.ne' hN.ne',log_exp,log_exp] at hl
  have ht := log_le_sub_one_of_pos (show (0:ℝ)<n*(ε/2) by positivity)
  rw [log_mul hN.ne' (by positivity)] at ht
  unfold C at hl
  unfold K at hl
  linarith only [ht,hlarge,hl]

lemma upper (cnt : LogCount Z h N) {b : ℝ}
    (ha : 0 < a) (hb : a < b)
    (hh : ∀ s, 0 ≤ s → (1+b)*s ≤ h s)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 ≤ x →
      N n (cap x) ≤ (n:ℝ)*(entropy a+ε)+x := by
  let A := log ((1+b)/(1+a))
  have hA : 0 < A := log_pos ((one_lt_div (by positivity : 0 < 1+a)).mpr (by linarith))
  have hcap : exp A * (1+a) = 1+b := by
    unfold A
    rw [exp_log (by have : 0 < b := ha.trans hb; positivity),div_mul_cancel₀ _ (by positivity)]
  filter_upwards [eventually_gt_atTop 0,indexBound Z ha hA he] with n hn hu
  intro x hx
  let K := ⌈(n:ℝ)/a⌉₊
  have hK : (n:ℝ)/a ≤ K := Nat.le_ceil _
  have hK' : 0 < K := by
    have : (0:ℝ) < K := (show (0:ℝ)<n/a by positivity).trans_le hK
    exact_mod_cast this
  have hg : exp A*((K:ℝ)+n) ≤ (1+b)*K := by
    rw [← hcap,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith only [(div_le_iff₀ ha).mp hK]
  obtain ⟨C⟩ := upperCover (x:=x) (Z:=Z) hn hK' hA hh hg
  exact (cnt.least n hn x _ C).trans (hu x hx)

theorem joint (cnt : LogCount Z h N) (ha : 0 < a)
    (support : ∀ s, 0 ≤ s → (1+a)*s ≤ h s)
    (tangent : ∀ b > a, ∃ Z₀, 0 < Z₀ ∧ Z₀ ≤ Z ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ Z₀ → h s ≤ (1+b)*s) :
    Joint N (entropy a) := by
  intro ε he
  have hc : ContinuousAt entropy a := by
    unfold entropy
    have h₁ : 1+a ≠ 0 := by positivity
    have h₂ : a ≠ 0 := ha.ne'
    fun_prop
  have he' : 0 < ε/2 := by positivity
  obtain ⟨u,hu,hu'⟩ := (((hc.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto entropy (𝓝[<] a) (𝓝 (entropy a))).eventually_lt_const
      (show entropy a < entropy a+ε/2 by linarith)).and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ha)).and
      self_mem_nhdsWithin)).exists
  obtain ⟨v,hv,hv'⟩ := (((hc.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto entropy (𝓝[>] a) (𝓝 (entropy a))).eventually_const_lt
      (show entropy a-ε/2 < entropy a by linarith)).and self_mem_nhdsWithin).exists
  obtain ⟨Z₀,hz,hz',hh⟩ := tangent v hv'
  obtain ⟨n₀,T,hl⟩ := lower (ha.trans hv') hz hz' hh he'
  obtain ⟨n₁,hup⟩ := eventually_atTop.mp
    (upper cnt hu'.1 hu'.2 support he')
  refine ⟨max (max n₀ n₁) 1,max T 0,?_⟩
  intro n hn x hx
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := and_assoc.symm.mp (by
    simpa only [max_le_iff,and_assoc] using hn :
    n₀ ≤ n ∧ n₁ ≤ n ∧ 1 ≤ n)
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hx
  obtain ⟨L,i,⟨C⟩,hcard⟩ := cnt.attained n h₂ x
  constructor
  · rw [hcard]
    exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (show entropy a - ε ≤ entropy v - ε/2 by linarith) (Nat.cast_nonneg n)) _)
      (hl n h₀ x h₃ L C)
  · exact (hup n h₁ x h₄).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (show entropy u + ε/2 ≤ entropy a + ε by linarith) (Nat.cast_nonneg n)) _)

#print axioms joint
end ArcCost.Endpoint

