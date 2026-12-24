import Cone

/-! Endpoint lower bounds via a uniform cube. All logarithms are natural.
The substitution yᵢ = exp (-λ zᵢ) makes the exponential packing a Lebesgue
volume problem. A first-moment bound on the product of the yᵢ replaces
conditional concentration for truncated exponentials. -/
open MeasureTheory Real Finset
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1200000

variable {m : ℕ}
abbrev Vec (m : ℕ) := Fin m → ℝ

def cube (m : ℕ) (r : ℝ) : Set (Vec m) :=
  Set.Icc (fun _ => r) (fun _ => 1)

lemma rectVolume {u v : Vec m} (huv : u ≤ v) :
    volume.real (Set.Icc u v) = ∏ i, (v i - u i) := by
  rw [Measure.real_def, Real.volume_Icc_pi, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => ENNReal.toReal_ofReal (sub_nonneg.mpr (huv i))

lemma cubeVolume {r : ℝ} (hr : r ≤ 1) :
    volume.real (cube m r) = (1-r)^m := by
  unfold cube
  rw [rectVolume (fun _ => hr)]
  simp

lemma cubeIntegral :
    ∫ x in cube m 0, ∏ i, x i = (1/2 : ℝ)^m := by
  have he : cube m 0 = Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [cube, Set.mem_Icc, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun ⟨a,b⟩ i => ⟨a i,b i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  rw [he, volume_pi, Measure.restrict_pi_pi]
  have hi : ∫ x in Set.Icc (0:ℝ) 1, x = 1/2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  simpa only [hi,Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin m) (μ := volume.restrict (Set.Icc (0:ℝ) 1))
      (fun x : ℝ => x))

def shell (m : ℕ) (B : ℝ) : Set (Vec m) :=
  {x ∈ cube m (exp (-B)) | (∏ i, x i) ≤ exp (-(m:ℝ)/2)}

lemma shell_finite (m : ℕ) (B : ℝ) : volume (shell m B) ≠ ⊤ :=
  ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (fun _ h => h.1))

theorem shellMass {B : ℝ} (hB : 0 ≤ B) :
    (1-exp (-B))^m - (exp (1/2)/2)^m ≤ volume.real (shell m B) := by
  let bad : Set (Vec m) := {x ∈ cube m 0 | exp (-(m:ℝ)/2) ≤ ∏ i, x i}
  have hsub : bad ⊆ cube m 0 := fun _ h => h.1
  have hc : Continuous (fun x : Vec m => ∏ i, x i) := by fun_prop
  have hb : MeasurableSet bad :=
    measurableSet_Icc.inter (measurableSet_le measurable_const hc.measurable)
  have hi : IntegrableOn (fun x : Vec m => ∏ i, x i) (cube m 0) volume :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have hbad : volume bad ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hsub)
  have hmarkov : volume.real bad * exp (-(m:ℝ)/2) ≤ (1/2:ℝ)^m := by
    rw [← cubeIntegral]
    refine (setIntegral_ge_of_const_le (f := fun x : Vec m => ∏ i, x i)
      hb hbad (fun _ h => h.2) (hi.mono_set hsub)).trans ?_
    exact setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Icc
      fun x hx => prod_nonneg fun i _ => hx.1 i) (Filter.Eventually.of_forall hsub)
  have hu : volume.real bad ≤ (exp (1/2)/2)^m := by
    apply le_of_mul_le_mul_right _ (exp_pos (-(m:ℝ)/2))
    refine hmarkov.trans_eq ?_
    rw [div_pow, div_pow, ← exp_nat_mul, div_mul_eq_mul_div, ← exp_add]
    ring_nf
    simp
  have hsplit : cube m (exp (-B)) ⊆ shell m B ∪ bad := by
    intro x hx
    rcases le_total (∏ i, x i) (exp (-(m:ℝ)/2)) with h|h
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨⟨fun i => (exp_pos _).le.trans (hx.1 i),hx.2⟩,h⟩
  have hv := (measureReal_mono (μ := volume) hsplit
    (measure_union_lt_top (lt_top_iff_ne_top.mpr (shell_finite m B))
      (lt_top_iff_ne_top.mpr hbad)).ne).trans (measureReal_union_le _ _)
  rw [cubeVolume (exp_le_one_iff.mpr (by linarith))] at hv
  linarith

def pull (l : ℝ) (x : Vec m) : Vec m := fun i => -log (x i)/l
def push (l : ℝ) (z : Vec m) : Vec m := fun i => exp (-l*z i)

lemma pull_mem {l B : ℝ} (hl : 0 < l) {x : Vec m} (hx : x ∈ shell m B) :
    (∀ i, 0 ≤ pull l x i ∧ pull l x i ≤ B/l) ∧
      (m:ℝ)/2 ≤ l * ∑ i, pull l x i := by
  have hp (i : Fin m) := (exp_pos _).trans_le (hx.1.1 i)
  constructor
  · intro i
    refine ⟨div_nonneg (neg_nonneg.mpr (log_nonpos (hp i).le (hx.1.2 i))) hl.le,
      div_le_div_of_nonneg_right ?_ hl.le⟩
    have h := log_le_log (exp_pos _) (hx.1.1 i)
    rw [log_exp] at h
    linarith
  · have he := log_le_log (prod_pos fun i (_ : i ∈ univ) => hp i) hx.2
    rw [Real.log_prod (fun i _ => (hp i).ne'),log_exp] at he
    simp only [pull, ← sum_div,sum_neg_distrib]
    rw [mul_div_cancel₀ _ hl.ne']
    linarith

lemma push_mem {l B : ℝ} (hl : 0 < l) {x s t : Vec m} (hx : x ∈ shell m B)
    (hc : ∀ i, s i ≤ pull l x i ∧ pull l x i ≤ t i) :
    x ∈ Set.Icc (push l t) (push l s) := by
  have he (i : Fin m) : push l (pull l x) i = x i := by
    simp only [push, pull, neg_mul, mul_div_cancel₀ _ hl.ne', neg_neg]
    exact exp_log ((exp_pos _).trans_le (hx.1.1 i))
  exact ⟨fun i => (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hc i).2
      (neg_nonpos.mpr hl.le))).trans_eq (he i),
    fun i => (he i).symm.trans_le (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (hc i).1 (neg_nonpos.mpr hl.le)))⟩

def entropy (a : ℝ) := log (1+a) / a + log (1+a) - log a

lemma sharp {a q : ℝ} (ha : 0 < a) (s t : ℝ) :
    exp (-(a*q)*s) - exp (-(a*q)*t) ≤
      exp (q*(t-(1+a)*s)-entropy a) := by
  let b := log (1+a)/a
  have hb : exp (a*b) = 1+a := by
    unfold b
    rw [mul_div_cancel₀ _ ha.ne',exp_log (by positivity)]
  have h := mul_le_mul_of_nonneg_left (ArcCost.intervalMass ha hb (q*(t-s)))
      (exp_pos (-(a*q)*s)).le
  calc
    _ = exp (-(a*q)*s) * (1-exp (-a*(q*(t-s)))) := by
      rw [mul_sub,mul_one,← exp_add]
      congr 2
      ring
    _ ≤ _ := h
    _ = _ := by
      have he : a/(1+a)= exp (log a - log (1+a)) := by
        rw [exp_sub,exp_log ha,exp_log (by positivity)]
      rw [he,← exp_add,← exp_add]
      congr 1
      unfold entropy b
      ring

lemma rectMass {s t : Vec m} {a q δ : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hst : s ≤ t)
    (cost : ∑ i, (t i - (1+a)*s i) ≤ (m:ℝ)*δ) :
    volume.real (Set.Icc (push (a*q) t) (push (a*q) s)) ≤
      exp ((m:ℝ)*(q*δ - entropy a)) := by
  have hh : push (a*q) t ≤ push (a*q) s := fun i =>
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hst i) (by simp; positivity))
  rw [rectVolume hh]
  refine (prod_le_prod₀ (fun i _ => sub_nonneg.mpr (hh i))
    (fun i _ => sharp (q := q) ha (s i) (t i))).trans ?_
  rw [← Real.exp_sum,Real.exp_le_exp,sum_sub_distrib,← mul_sum,sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left cost hq.le]

#print axioms shellMass
#print axioms rectMass
end ArcCost.Endpoint

