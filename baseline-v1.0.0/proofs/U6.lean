import U6Est
import Count6

/-! A near-critical upper estimate, uniform over a cone of square-root caps,
and the sharp critical coefficient for fixed r. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
namespace U6
set_option maxHeartbeats 1800000

lemma lowLog {u a : ℝ} (hu : 0 < u) (ha : 0 < a) :
    ∀ᶠ y : ℝ in atTop, log (a*y) ≤ u*y := by
  have ht : Tendsto (fun y : ℝ => log y / y) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hp := half_pos hu
  filter_upwards [ht.eventually_le_const hp,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (log a / (u/2))] with y h hy h'
  rw [log_mul ha.ne' hy.ne']
  linarith only [(div_le_iff₀ hy).mp h,(div_le_iff₀ hp).mp h']

lemma lowLogNat {u : ℝ} (hu : 0 < u) :
    ∀ᶠ m : ℕ in atTop, log m ≤ u*m := by
  have hl := lowLog hu (a := 1) zero_lt_one
  simpa only [one_mul] using
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hl)

lemma pickMoment {c r ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ A < 3 ∧
      2*log 2*sqrt (3*c)*r - ε ≤ 2*log 2*sqrt (c*A)*r := by
  let f (a : ℝ) := 2*log 2*sqrt (c*a)*r
  have ht : Tendsto f (𝓝[<] (3:ℝ)) (𝓝 (f 3)) :=
    (show Continuous f by unfold f; fun_prop).continuousWithinAt
  have hf : 2*log 2*sqrt (3*c)*r - ε < f 3 := by
    unfold f
    rw [mul_comm c]
    linarith
  have hx : ∀ᶠ a : ℝ in 𝓝[<] (3:ℝ), 0 < a :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  have hy : ∀ᶠ a : ℝ in 𝓝[<] (3:ℝ), a < 3 := self_mem_nhdsWithin
  exact (hx.and (hy.and (ht.eventually_const_le hf))).exists

lemma window {v H b A B : ℝ} (hv : 0 < v) (hh : 0 < H) (hb : 0 < b)
    (hgap : A < B) :
    ∃ t : ℝ, 0 < t ∧ 2*v*t ≤ 1 ∧ H*(2*v*t) ≤ B-A ∧ 2*log 2*v*t ≤ b/2 := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  let t := min (1/(2*v)) (min ((B-A)/(H*(2*v))) (b/2/(2*log 2*v)))
  refine ⟨t,by unfold t; have := sub_pos.mpr hgap; positivity,?_,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  · rw [← mul_assoc,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp
      ((min_le_right _ _).trans (min_le_left _ _))
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp
      ((min_le_right _ _).trans (min_le_right _ _))

end U6

open U6

/-- Quantitative near-critical theorem. Choose any fixed second-moment
threshold A below 3. The implicit upper threshold t depends on c and A,
and is independent of both the scale x and the dimension. -/
theorem nearCriticalUpper {Z c A : ℝ} {h : ℝ → ℝ}
    (hz : 0 < Z) (hc : 0 < c) (ha : 0 < A) (ha' : A < 3)
    (support : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x ≤ t*m →
      countLog Z h m ((x/m)^2) ≤
        m*log 4 + (1/2)*log m - 2*log 2*sqrt (c*A)*x + log (221*log m) := by
  obtain ⟨B,hgap,hb⟩ := exists_between ha'
  obtain ⟨H,b,hh,hb',unusual⟩ := atypicalBound hb
  let β := min b (log 4)
  have hβ : 0 < β := lt_min hb' (log_pos (by norm_num))
  let v := sqrt (c*A)
  have hv : 0 < v := sqrt_pos_of_pos (by positivity)
  have hv' : v^2 = c*A := Real.sq_sqrt (by positivity)
  obtain ⟨t,ht,ht₁,ht₂,ht₃⟩ := window hv hh hβ hgap
  refine ⟨t,ht,?_⟩
  have tn : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [tn.eventually (eventually_ge_atTop 2),
    tn.eventually (eventually_ge_atTop Z),
    (tendsto_log_atTop.comp tn).eventually (eventually_ge_atTop 1),
    lowLogNat hβ] with m hm hZ hl hs
  intro x hx hxm
  have hm' : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have small : 2*v*x ≤ m := by
    linarith only [mul_le_mul_of_nonneg_left hxm (by positivity : 0 ≤ 2*v),
      mul_le_mul_of_nonneg_right ht₁ (Nat.cast_nonneg m)]
  have margin : H*(2*v*x) ≤ (B-A)*m := by
    linarith only [mul_le_mul_of_nonneg_left hxm (by positivity : 0 ≤ H*(2*v)),
      mul_le_mul_of_nonneg_right ht₂ (Nat.cast_nonneg m)]
  have bound : (1/2)*log m + 2*log 2*v*x ≤ β*m := by
    linarith only [hs,mul_le_mul_of_nonneg_left hxm (by positivity : 0 ≤ 2*log 2*v),
      mul_le_mul_of_nonneg_right ht₃ (Nat.cast_nonneg m)]
  have hg : (1/2)*log m + 2*log 2*v*x ≤ log 4*m :=
    bound.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg m))
  have hb'' : (1/2)*log m + 2*log 2*v*x ≤ b*m :=
    bound.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg m))
  have f := estimate hz hc support hm hZ hl hv.le hv' hh.le hx small margin hg hb''
    (sharpComps m _ hm') (unusual m)
  apply f.trans_eq
  unfold core v
  ring

theorem criticalUpper {Z c r : ℝ} {h : ℝ → ℝ}
    (hz : 0 < Z) (hc : 0 < c) (hr : 0 < r)
    (support : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, countLog Z h m ((r * Real.log m / m)^2) ≤
      m * Real.log 4 + (1/2 - 2 * Real.log 2 * Real.sqrt (3*c) * r + ε) * Real.log m := by
  obtain ⟨A,ha,ha',close⟩ := pickMoment (c:=c) (r:=r) (half_pos he)
  obtain ⟨t,ht,main⟩ := nearCriticalUpper hz hc ha ha' support
  have tl : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [main,tl.eventually (eventually_ge_atTop 0),
    (tl.const_mul_atTop hr).eventually (eventually_ge_atTop 1),
    lowLogNat (div_pos ht hr),tl.eventually (lowLog (half_pos he)
      (show (0:ℝ) < 221 by norm_num))] with m hm hl hx hsmall herr
  have hxm : r * log m ≤ t*m := by
    rw [div_mul_eq_mul_div] at hsmall
    linarith only [(le_div_iff₀ hr).mp hsmall]
  refine (hm (r*log m) hx hxm).trans ?_
  linarith only [mul_le_mul_of_nonneg_right close hl,herr]

#print axioms nearCriticalUpper
#print axioms criticalUpper
end ArcCost.Endpoint
