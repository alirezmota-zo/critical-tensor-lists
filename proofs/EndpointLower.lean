import EndpointPacking
import EndpointPhase

/-! Geometric scale construction and the sharp one-sided joint estimate. -/
open MeasureTheory Filter Topology Real Finset
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1800000
variable {m : ℕ} {L : Type} [Fintype L] {Z a B : ℝ} {h : ℝ → ℝ}

lemma scaleGap {p q δ : ℝ} (hm : 0 < m) (ha : 0 < a) (hp : 0 < p)
    (hq : 0 < q) (hδ : q*δ ≤ 1)
    (hgap : p * (2*(a+(1+a)*B)) < q) :
    (m:ℝ)*δ+(1+a)*(m*(B/(a*q))) < (m:ℝ)/2/(a*p) := by
  have h : δ ≤ 1/q := (le_div_iff₀ hq).mpr (by linarith)
  have he : (m:ℝ)*(1/q)+(1+a)*(m*(B/(a*q))) < (m:ℝ)/2/(a*p) := by
    field_simp
    linarith
  exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left h (by positivity)) _) he

lemma logLower (C : Cover m L Z (cap B) h) {Z₀ W η A Q : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hw : 0 < W)  (hA : 0 < A)
    (hQ : 0 < Q) (hz : W/(a*Q) ≤ Z₀) (hz' : Z₀ ≤ Z)
    (hh : ∀ s, 0 ≤ s → s ≤ Z₀ → h s ≤ (1+a)*s)
    (hW : exp ((m:ℝ)*(-η)) ≤ (1-exp (-W))^m - (exp (1/2)/2)^m)
    (hgap : 2*(a+(1+a)*W) < exp A)
    (htiny : Q * exp (-(exp B/2)) ≤ min η 1) :
    (m:ℝ)*(entropy a-2*η) + B - log (2*A) ≤ log (Fintype.card L) := by
  classical
  let R (j : ℕ) := Q * exp (A * j)
  let n := ⌊exp B/(2*A)⌋₊+1
  let F := (range n).image R
  have hR : StrictMono R := by
    intro i j hij
    exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_pos_left
      (by exact_mod_cast hij) hA)) hQ
  have hr : ∀ q ∈ F, 0 < q ∧ W/(a*q) ≤ Z₀ ∧ q*cap B ≤ min η 1 := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    have hQj : Q ≤ R j := by
      simpa [R] using (hR.monotone (Nat.zero_le j))
    refine ⟨hQ.trans_le hQj, (div_le_div_of_nonneg_left hw.le (mul_pos ha hQ)
      (mul_le_mul_of_nonneg_left hQj ha.le)).trans hz, ?_⟩
    have ht : (j:ℝ) ≤ exp B/(2*A) :=
      le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hj)))
        (Nat.floor_le (by positivity))
    unfold R cap
    rw [mul_assoc,← exp_add]
    exact le_trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith [(le_div_iff₀ (by positivity : 0 < 2*A)).mp ht] :
        A*j + -exp B ≤ -(exp B/2))) hQ.le) htiny
  have hsep (p) (hp : p ∈ F) (q) (hq : q ∈ F) (hpq : p < q) :
      p*(2*(a+(1+a)*W)) < q := by
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left hgap (hr p hp).1) ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    have hij : i < j := lt_of_not_ge fun h => (not_le.mpr hpq) (hR.monotone h)
    calc
      _ = R (i+1) := by unfold R; push_cast; rw [mul_add,mul_one,exp_add,mul_assoc]
      _ ≤ _ := hR.monotone hij
  have hs := packing C F hw.le ha hz' hh (ε := η)
    (fun q hq => ⟨(hr q hq).1,(hr q hq).2.1,((hr q hq).2.2.trans (min_le_left _ _))⟩)
    (fun p hp q hq h => scaleGap hm ha (hr p hp).1 (hr q hq).1
      ((hr q hq).2.2.trans (min_le_right _ _)) (hsep p hp q hq h))
  have hn : exp B/(2*A) ≤ (F.card:ℝ) := by
    unfold F
    rw [card_image_of_injective _ hR.injective,card_range]
    unfold n
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hmain : exp (B-log (2*A))*exp ((m:ℝ)*(-η)) ≤
      (Fintype.card L:ℝ)*exp ((m:ℝ)*(η-entropy a)) := by
    rw [exp_sub,exp_log (by positivity)]
    exact (mul_le_mul hn hW (exp_pos _).le (by positivity)).trans hs
  have hl := log_le_log (mul_pos (exp_pos _) (exp_pos _)) hmain
  have hcard : (0:ℝ) < Fintype.card L := pos_of_mul_pos_left
    (lt_of_lt_of_le (mul_pos (exp_pos _) (exp_pos _)) hmain) (exp_pos _).le
  rw [log_mul (exp_pos _).ne' (exp_pos _).ne',
    log_mul hcard.ne' (exp_pos _).ne',log_exp,log_exp,log_exp] at hl
  linarith

/-- An arbitrary upper tangent 1+a on a right neighborhood of zero
gives the log-count lower bound, uniformly over all sufficiently small caps. -/
theorem lower {Z₀ : ℝ} (ha : 0 < a) (hz : 0 < Z₀) (hz' : Z₀ ≤ Z)
    (hh : ∀ s, 0 ≤ s → s ≤ Z₀ → h s ≤ (1+a)*s)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n₀ : ℕ, ∃ T : ℝ, ∀ n ≥ n₀, ∀ x ≥ T, ∀ (J : Type) [Fintype J],
    Cover n J Z (cap x) h →
    (n:ℝ)*(entropy a - ε)+x ≤ log (Fintype.card J) := by
  obtain ⟨W,hw,hc⟩ := concentrated (show 0 < ε/4 by positivity)
  let A := 2*(a+(1+a)*W)
  have hA : 0 < A := by unfold A; positivity
  have heA : 2*(a+(1+a)*W) < exp A := by
    change A < exp A
    linarith [add_one_le_exp A]
  let Q := W/(a*Z₀)
  have hQ : 0 < Q := by unfold Q; positivity
  have hQZ : W/(a*Q) ≤ Z₀ := by unfold Q; field_simp; exact le_rfl
  have hscale : Tendsto (fun n : ℕ => (n:ℝ)*(ε/2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp ((hc.and (eventually_gt_atTop 0)).and
    (hscale.eventually (eventually_ge_atTop (log (2*A)))))
  have hl : Tendsto (fun x : ℝ => Q*exp (-(exp x/2))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_exp_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2))).const_mul Q
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (hl.eventually_lt_const (show (0:ℝ) < min (ε/4) 1 by positivity))
  refine ⟨n₀,T,?_⟩
  intro n h₁ x h₂ J inst C
  have h := logLower C (hn n h₁).1.2 ha hw
    hA hQ hQZ hz' hh (hn n h₁).1.1 heA (hT x h₂).le
  linarith only [h,(hn n h₁).2]

#print axioms lower
end ArcCost.Endpoint

