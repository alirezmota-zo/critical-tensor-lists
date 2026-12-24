import U6Adaptive

/-! Uniform count in the window x=m√δ≥1 with adaptive scales.
The log-log loss from constant spacing in log w disappears. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
namespace U6
set_option maxHeartbeats 1800000

variable {m n : ℕ} {Z c A B H v x b L : ℝ} {h : ℝ → ℝ}

theorem adaptiveEstimate (hz : 0 < Z) (hc : 0 < c)
    (support : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s)
    (hm : 0 < m)
    (hv : 0 < v) (hva : v^2 = c*A) (ha : A < 3) (hh : 0 ≤ H)
    (hx : 0 < x) (small : 2*v*x ≤ m)
    (margin : H*(2*v*x) ≤ (B-A)*m)
    (hb : (1/2)*log m + 2*log 2*v*x ≤ b*m)
    (unusual : ((rare m H B).card : ℝ) ≤ 2 * (4:ℝ)^m * exp (-b*m))
    (hl : 0 < L) (hn : (n:ℝ) ≤ L*m)
    (hnet : ScaleNet m n v (x/m) Z) :
    countLog Z h m ((x/m)^2) ≤
      m*log 4 + (1/2)*log m - 2*log 2*v*x + log (10*L) := by
  let K := quota m v x
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hk : 0 < K := Nat.succ_pos _
  have hkm : K ≤ m+1 := Nat.succ_le_succ <| Nat.ceil_le.mpr
    (sub_le_self _ (by positivity))
  have hku : (K:ℝ) ≤ m - 2*v*x + 2 := by
    unfold K quota
    push_cast
    linarith only [Nat.ceil_lt_add_one (sub_nonneg.mpr small)]
  have hdef : (m:ℝ)+1-K ≤ 2*v*x := by
    unfold K quota
    push_cast
    linarith only [Nat.le_ceil ((m:ℝ)-2*v*x)]
  have hmargin := (mul_le_mul_of_nonneg_left hdef hh).trans margin
  have hprice : (m:ℝ)+1-K ≤ 2*v*(x/m)*m := by
    rw [mul_assoc,div_mul_cancel₀ _ hm'.ne']
    exact hdef
  have cov := adaptiveCover hm hz hc hv (by positivity) hva ha support
    hk hkm hh hmargin hprice hnet
  obtain ⟨hp,hn'⟩ := adaptiveSize hz cov
  have hsum := add_le_add (ordinaryCount hm hku (sharpComps m K hm))
    (rareCount hb unusual)
  have hbnd := hn'.trans (mul_le_mul hn hsum (by positivity) (by positivity))
  unfold countLog
  calc
    _ ≤ log ((10*L) * m * exp (core m v x)) := by
      apply log_le_log (by exact_mod_cast hp)
      exact hbnd.trans_eq (by ring)
    _ = _ := by
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_exp]
      unfold core
      ring

/-- For all sufficiently large dimensions and all 0 < x ≤ tm, only the
cardinality of an explicit scalar net is needed. -/
theorem adaptiveWindow (hz : 0 < Z) (hc : 0 < c) (ha : 0 < A) (ha' : A < 3)
    (support : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 0 < x → x ≤ t*m →
      ∀ (n : ℕ) (L : ℝ), 0 < L → (n:ℝ) ≤ L*m →
      ScaleNet m n (sqrt (c*A)) (x/m) Z →
      countLog Z h m ((x/m)^2) ≤
        m*log 4 + (1/2)*log m - 2*log 2*sqrt (c*A)*x + log (10*L) := by
  obtain ⟨B,hgap,hb⟩ := exists_between ha'
  obtain ⟨H,b,hh,hb',unusual⟩ := atypicalBound hb
  let v := sqrt (c*A)
  have hv : 0 < v := sqrt_pos_of_pos (by positivity)
  have hv' : v^2 = c*A := Real.sq_sqrt (by positivity)
  obtain ⟨t,ht,ht₁,ht₂,ht₃⟩ := window hv hh hb' hgap
  refine ⟨min t 1,lt_min ht zero_lt_one,min_le_right _ _,?_⟩
  filter_upwards [eventually_gt_atTop 0,lowLogNat hb'] with m hm hs
  intro x hx hmin n L hl hn hnet
  have hxm := hmin.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg m))
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have small : 2*v*x ≤ m := by
    linarith only [mul_le_mul_of_nonneg_left hxm (by positivity : 0 ≤ 2*v),
      mul_le_mul_of_nonneg_right ht₁ (Nat.cast_nonneg m)]
  have margin : H*(2*v*x) ≤ (B-A)*m := by
    linarith only [mul_le_mul_of_nonneg_left hxm (by positivity : 0 ≤ H*(2*v)),
      mul_le_mul_of_nonneg_right ht₂ (Nat.cast_nonneg m)]
  have bound : (1/2)*log m + 2*log 2*v*x ≤ b*m := by
    linarith only [hs,mul_le_mul_of_nonneg_left hxm (by positivity : 0 ≤ 2*log 2*v),
      mul_le_mul_of_nonneg_right ht₃ (Nat.cast_nonneg m)]
  exact adaptiveEstimate hz hc support hm hv hv' ha' hh.le hx small
    margin bound (unusual m) hl hn hnet

end U6
open U6

/-- Uniform on 1 ≤ x ≤ tm. This includes the negative (1/2) log x term,
with no growth of the additive constant as x varies. -/
theorem adaptiveCriticalUpper {Z c A : ℝ} {h : ℝ → ℝ}
    (hz : 0 < Z) (hc : 0 < c) (ha : 0 < A) (ha' : A < 3)
    (support : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s) :
    ∃ t C : ℝ, 0 < t ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x ≤ t*m →
      countLog Z h m ((x/m)^2) ≤
        m*log 4 + (1/2)*log m - 2*log 2*sqrt (c*A)*x - (1/2)*log x + C := by
  obtain ⟨t,ht,ht',main⟩ := adaptiveWindow hz hc ha ha' support
  let v := sqrt (c*A)
  let C := 2*meshConst Z v+2
  have hv : 0 < v := sqrt_pos_of_pos (by positivity)
  have hC : 0 < C := by unfold C; have := meshConst_pos hz.le hv; positivity
  refine ⟨t,log (10*C),ht,?_⟩
  filter_upwards [main] with m hm
  intro x hx hxm
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hmx := hxm.trans (mul_le_of_le_one_left (Nat.cast_nonneg m) ht')
  obtain ⟨n,hn,hnet⟩ := adaptiveMesh hz.le hv hx hmx
  have hn' : (n:ℝ) ≤ C / sqrt x * m := by rw [div_mul_eq_mul_div]; exact hn
  refine (hm x hx' hxm n _ (by positivity) hn' hnet).trans_eq ?_
  rw [← mul_div_assoc,log_div (by positivity) (by positivity),log_sqrt hx'.le]
  ring

theorem sharpUpper6 {Z c ε : ℝ} {h : ℝ → ℝ} (hz : 0 < Z) (hc : 0 < c)
    (support : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s) (he : 0 < ε) :
    ∃ t R : ℝ, 0 < t ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x ≤ t*m →
      countLog Z h m ((x/m)^2) ≤
        m*log 4 + (1/2)*log m - (2*log 2*sqrt (3*c)-ε)*x + R := by
  obtain ⟨A,ha,ha',close⟩ := pickMoment (c:=c) (r:=1) he
  obtain ⟨t,C,ht,main⟩ := adaptiveCriticalUpper hz hc ha ha' support
  refine ⟨t,C,ht,?_⟩
  filter_upwards [main] with m hm
  intro x hx hxm
  apply (hm x hx hxm).trans
  linarith only [log_nonneg hx,mul_le_mul_of_nonneg_right close (zero_le_one.trans hx)]

#print axioms adaptiveCriticalUpper
#print axioms sharpUpper6
end ArcCost.Endpoint
