import EndpointJoint

/-! The log-count is the logarithm of a natural minimum, not a formal
variable. The slope parameter here is a = κ − 1. -/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1200000

def sizes (Z : ℝ) (h : ℝ → ℝ) (n : ℕ) (δ : ℝ) : Set ℕ :=
  {k | ∃ (L : Type) (_ : Fintype L), Nonempty (Cover n L Z δ h) ∧ k = Fintype.card L}

def countLog (Z : ℝ) (h : ℝ → ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  log (↑(sInf (sizes Z h n δ)) : ℝ)

variable {Z a : ℝ} {h : ℝ → ℝ}

lemma coverExists (ha : 0 < a) (support : ∀ s, 0 ≤ s → (1+a)*s ≤ h s)
    (Z : ℝ) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (sizes Z h n (cap x)).Nonempty := by
  let b := a/2
  have hb : 0 < b := by unfold b; positivity
  let A := log ((1+a)/(1+b))
  have hA : 0 < A := log_pos ((one_lt_div (by positivity : 0 < 1+b)).mpr
    (by unfold b; linarith))
  have hcap : exp A * (1+b) = 1+a := by
    unfold A
    rw [exp_log (by positivity),div_mul_cancel₀ _ (by positivity)]
  let K := ⌈(n:ℝ)/b⌉₊
  have hK : (n:ℝ)/b ≤ K := Nat.le_ceil _
  have hK' : 0 < K := by
    have : (0:ℝ) < K := (show (0:ℝ)<n/b by positivity).trans_le hK
    exact_mod_cast this
  have hg : exp A*((K:ℝ)+n) ≤ (1+a)*K := by
    rw [← hcap,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith only [(div_le_iff₀ hb).mp hK]
  exact ⟨Fintype.card (Index n K Z A x),Index n K Z A x,inferInstance,upperCover (x:=x) (Z:=Z) hn hK' hA support hg,rfl⟩

lemma minimumLaw (hz : 0 < Z) (ha : 0 < a)
    (support : ∀ s, 0 ≤ s → (1+a)*s ≤ h s) :
    LogCount Z h (countLog Z h) := by
  constructor
  · intro n hn x
    obtain ⟨L,i,hc,he⟩ := Nat.sInf_mem (coverExists ha support Z hn x)
    refine ⟨L,i,hc,?_⟩
    rw [countLog,he]
  · intro n hn x J i C
    have hminimal : sInf (sizes Z h n (cap x)) ≤ Fintype.card J :=
      Nat.sInf_le (show Fintype.card J ∈ sizes Z h n (cap x) from ⟨J,i,⟨C⟩,rfl⟩)
    obtain ⟨L,j,⟨D⟩,he⟩ := Nat.sInf_mem (coverExists ha support Z hn x)
    obtain ⟨l,_⟩ := D.covers (fun _ => 0) (fun _ => ⟨le_rfl,hz.le⟩)
    have : Nonempty L := ⟨l⟩
    apply log_le_log _ (Nat.cast_le.mpr hminimal)
    rw [he]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card L)

/-- Right-tangent hypotheses for the endpoint interval problem. -/
structure Slopes (Z a : ℝ) (h : ℝ → ℝ) : Prop where
  length : 0 < Z
  slope : 0 < a
  support : ∀ s, 0 ≤ s → (1+a)*s ≤ h s
  tangent : ∀ b > a, ∃ Z₀, 0 < Z₀ ∧ Z₀ ≤ Z ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ Z₀ → h s ≤ (1+b)*s

theorem endpointJoint (H : Slopes Z a h) :
    Joint (countLog Z h) (entropy a) :=
  joint (minimumLaw H.length H.slope H.support) H.slope H.support H.tangent

lemma entropy_eq (ha : 0 < a) :
    entropy a = log ((1+a)^((1+a)/a) / a) := by
  rw [log_div (by positivity) ha.ne',Real.log_rpow (by positivity)]
  unfold entropy
  field_simp

/-- The three phases for any excess and budget with the given exact
threshold equivalence. At the critical rate only, use the padding inequality.
The zero-dimensional terms are normalized separately. -/
theorem transition (H : Slopes Z a h) {E B : ℕ → ℝ} {r : ℝ}
    (inv : ∀ n x, 0 < n → (E n ≤ cap x ↔ countLog Z h n (cap x) ≤ B n))
    (pos : ∀ n, 0 < n → 0 < E n)
    (rate : Tendsto (fun n => B n / n) atTop (𝓝 r))
    {P : ℝ} (hP : 0 < P)
    (pad : ∀ m n : ℕ, 0 < n → n ≤ m → ∀ x, countLog Z h n (cap x) ≤ B m →
      (m:ℝ)*E m ≤ n * cap x + ((m:ℝ)-n)*P) :
    (r < entropy a → ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, d < E n) ∧
    (r = entropy a → Tendsto E atTop (𝓝 0)) ∧
    (entropy a < r → Tendsto E atTop (𝓝 0) ∧
       Tendsto (fun n => depth (E n)/n) atTop (𝓝 (r-entropy a))) := by
  let E' (n : ℕ) := if n = 0 then 1 else E n
  let N' (n : ℕ) (δ : ℝ) := if n = 0 then B 0 + 1 else countLog Z h n δ
  have hp (n : ℕ) : 0 < E' n := by
    by_cases hn : n = 0
    · simp [E',hn]
    · simpa [E',hn] using pos n (Nat.pos_of_ne_zero hn)
  have he : E' =ᶠ[atTop] E := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [E',hn.ne']
  have hi (n : ℕ) (x : ℝ) : E' n ≤ cap x ↔ N' n (cap x) ≤ B n := by
    by_cases hn : n = 0
    · have hc : cap x < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (exp_pos _))
      simp [E',N',hn,hc.not_ge]
    · simpa [E',N',hn] using inv n x (Nat.pos_of_ne_zero hn)
  have hj : Joint N' (entropy a) := by
    intro ε hε
    obtain ⟨n₀,T,hN⟩ := endpointJoint H ε hε
    refine ⟨max n₀ 1,T,?_⟩
    intro n hn x hx
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
    simpa [N',show n ≠ 0 by omega] using hN n h₁ x hx
  refine ⟨fun hr => ?_,fun hr => ?_,fun hr => ?_⟩
  · obtain ⟨d,hd,ht⟩ := below hj hi rate hr
    refine ⟨d,hd,?_⟩
    filter_upwards [ht,he] with n hn hne
    exact hn.trans_eq hne
  · subst r
    refine Tendsto.congr' he (critical hj (entropy_pos H.slope) (fun n => (hp n).le) rate hP ?_)
    intro m n hn hnm x hx
    have hm := hn.trans_le hnm
    simpa only [E',ite_eq_right hm.ne'] using pad m n hn hnm x (by
      simpa [N',hn.ne'] using hx)
  · obtain ⟨h₁,h₂⟩ := above hj hi hp rate hr
    refine ⟨h₁.congr' he,h₂.congr' ?_⟩
    filter_upwards [he] with n hn
    rw [hn]

#print axioms entropy_eq
#print axioms endpointJoint
#print axioms transition
end ArcCost.Endpoint

