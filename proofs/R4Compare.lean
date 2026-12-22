import Theorem6
open Real Filter Topology ArcCost ArcCost.Endpoint
noncomputable section
namespace R6Audit
set_option maxHeartbeats 1900000

theorem nondegenerate {p : Physical} {a b : ℕ} (H : p.Match a b) :
    0 < a ∧ 0 < b ∧ a ≠ b := by
  have ht := H.total
  have hr := H.radius
  have hs : p.d^2 < p.P^2 := pow_lt_pow_left₀ p.hdP p.hd.le (show 2 ≠ (0:ℕ) by decide)
  have hp : 0 < (a:ℝ) * b := by
    rw [ht] at hr hs
    nlinarith only [hs,hr]
  have ha : 0 < (a:ℝ) := pos_of_mul_pos_left hp (Nat.cast_nonneg b)
  have hb : 0 < (b:ℝ) := pos_of_mul_pos_right hp (Nat.cast_nonneg a)
  refine ⟨by exact_mod_cast ha,by exact_mod_cast hb,?_⟩
  intro e
  subst b
  rw [ht] at hr
  nlinarith only [hr,sq_pos_of_pos p.hd]

open OAI.LinearAlgebra.SpectralBooks SiteTensor Finset in
theorem oneNonzero {U F X : Type} [Fintype U] [Nonempty U] [Field F] [MetricSpace X]
    (P : SpectralPlacementPrices F X) (p : U → X) :
    ∃ c : ℝ, 0 ≤ c ∧ c = P.price (Raw.diagonal U F (Fin 2)) p ∧
    ∀ {J : Type} [Fintype J] [Nonempty J] (T : Raw.{0} U F)
      (Z : J → (∀ u, T.Leg u) → F), T.coeff ≠ 0 → T.coeff = ∑ j, Z j →
      ∃ j, Z j ≠ 0 ∧ P.price T p ≤
        P.price { T with coeff := Z j } p + c*Real.logb 2 (Fintype.card J) := by
  classical
  rcases P.all_zero_or_normalized_at p with h|⟨φ,c,hc,h⟩
  · refine ⟨0,le_rfl,by rw [h],?_⟩
    intro J _ _ T Z hn he
    have hne : ∃ j, Z j ≠ 0 := by
      by_contra! hZ
      exact hn (by simpa [hZ] using he)
    obtain ⟨j,hj⟩ := hne
    exact ⟨j,hj,by simp [h]⟩
  refine ⟨c,hc.le,?_,?_⟩
  · rw [h,rawLogPrice,ofRaw_diagonal_fin_eq_natCast]
    change c = c * Real.logb 2 (normalizedSpectrum.toRingHom φ ((2:ℕ) : TC U F) : ℝ)
    rw [map_natCast]
    norm_num [Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  intro J _ _ T Z hn he
  obtain ⟨j,hnj,hj⟩ := ordinary_sum_logb_le φ Z (he ▸ hn) hc.le
  rw [← he] at hj
  exact ⟨j,hnj,by rw [h,h]; exact hj⟩

/-- R4 proposed small-cap order for the R6 class.
Use logarithmic input to avoid real powers and state the output in logs. -/
theorem deepCounts {Z c : ℝ} {h : ℝ → ℝ} (H : Curved6 Z c h) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, ∀ᶠ m : ℕ in atTop, ∀ δ : ℝ, 0 < δ → (2+η)*log m ≤ -log δ →
      |countLog Z h m δ - center6 m - log (-log δ)| ≤ B := by
  obtain ⟨R,hR,T⟩ := tiny6 H
  let a := η/(2*(2+η))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨R+|log a|+|log 2|,?_⟩
  filter_upwards [T,eventually_gt_atTop 0,log6_top.eventually (eventually_ge_atTop 1)]
    with m hm hm' hlog δ hd hc
  have mp : (0:ℝ) < m := by exact_mod_cast hm'
  change 1 ≤ log m at hlog
  let T₀ := -log δ
  have hηm : 0 ≤ η*log m := mul_nonneg hη.le (by linarith)
  have hT : 2 ≤ T₀ := by unfold T₀; linarith
  have hTp : 0 < T₀ := by linarith
  let x := (m:ℝ) * sqrt δ
  have hx : 0 < x := by unfold x; positivity
  have he : log x = log m-T₀/2 := by
    unfold x T₀
    rw [log_mul mp.ne' (by positivity),log_sqrt hd.le]
    ring
  have lt : a*T₀ ≤ 1-log x := by
    unfold a
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),he]
    unfold T₀
    linarith
  have hut : 1-log x ≤ 2*T₀ := by linarith
  have hx' : x ≤ 1 := by
    apply (log_le_log_iff hx zero_lt_one).mp
    rw [log_one,he]
    unfold T₀
    linarith
  have g := hm x hx hx'
  have eh : (x/m)^2 = δ := by
    unfold x
    rw [mul_div_cancel_left₀ _ mp.ne',sq_sqrt hd.le]
  rw [eh] at g
  have lo := log_le_log (mul_pos ha hTp) lt
  have hi := log_le_log ((mul_pos ha hTp).trans_le lt) hut
  rw [log_mul ha.ne' hTp.ne'] at lo
  rw [log_mul (by norm_num) hTp.ne'] at hi
  obtain ⟨g1,g2⟩ := abs_le.mp g
  change |countLog Z h m δ - center6 m - log T₀| ≤ _
  apply abs_le.mpr
  constructor
  · linarith only [lo,g1,neg_le_abs (log a),abs_nonneg (log 2)]
  · linarith only [hi,g2,le_abs_self (log 2),abs_nonneg (log a)]

#print axioms nondegenerate
#print axioms oneNonzero
#print axioms deepCounts
end R6Audit
end
