import U6Boxes

/-! Quantitative estimates. Floors and ceilings are accounted for at finite m.
The full loss outside the main m and log m terms is log (221 log m). -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
namespace U6
set_option maxHeartbeats 1800000

variable {m K : ℕ} {Z c D A B H v x b : ℝ} {h : ℝ → ℝ}

def core (m : ℕ) (v x : ℝ) : ℝ :=
  m * log 4 - ((1/2)*log m + 2*log 2*v*x)

/-- The loss of two units in K costs a factor four. -/
lemma ordinaryCount (hm : 0 < m)
    (hk : (K:ℝ) ≤ m - 2*v*x + 2)
    (bound : ((comps m K).card : ℝ) ≤ 2 * (2:ℝ)^(m+K) / sqrt m) :
    ((comps m K).card : ℝ) ≤ 8 * exp (core m v x) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have lg : 0 < log 2 := log_pos (by norm_num)
  have lg4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  apply bound.trans
  rw [← log_le_log_iff (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_sqrt hm'.le,
    log_mul (by positivity) (by positivity),log_exp,core,
    show (8:ℝ) = 2^3 by norm_num,log_pow,lg4]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hk lg.le]

lemma rareCount
    (hb : (1/2)*log m + 2*log 2*v*x ≤ b*m)
    (bound : ((rare m H B).card : ℝ) ≤ 2 * (4:ℝ)^m * exp (-b*m)) :
    ((rare m H B).card : ℝ) ≤ 2 * exp (core m v x) := by
  apply bound.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp,core]
  linarith only [hb]

lemma rawEstimate (hz : 0 < Z)
    (cov : Nonempty (Cover m (Boxes m K H B) Z (D^2) h))
    (hm : (2:ℝ) ≤ m) (hl : 1 ≤ log m)
    (hn : 0 ≤ core m v x)
    (hk : (K:ℝ) ≤ m - 2*v*x + 2)
    (hb : (1/2)*log m + 2*log 2*v*x ≤ b*m)
    (ordinary : ((comps m K).card : ℝ) ≤ 2 * (2:ℝ)^(m+K) / sqrt m)
    (unusual : ((rare m H B).card : ℝ) ≤ 2 * (4:ℝ)^m * exp (-b*m)) :
    countLog Z h m (D^2) ≤ core m v x + log m + log (221 * log m) := by
  have hm' : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have hm1 : (1:ℝ) ≤ m := by linarith
  have hl' : 0 < log m := by linarith
  have hsum := add_le_add (ordinaryCount hm' hk ordinary) (rareCount hb unusual)
  have ht := mul_le_mul (tierBound hl hm1) hsum
    (by positivity) (by positivity)
  have h1 : 1 ≤ (m:ℝ)*log m*exp (core m v x) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hm1 hl) (one_le_exp_iff.mpr hn)
  apply (coverSize hz cov).trans
  calc
    _ ≤ log (exp (core m v x) * m * (221 * log m)) := by
      apply log_le_log (by positivity)
      linarith only [ht,h1]
    _ = _ := by
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_exp]

def quota (m : ℕ) (v x : ℝ) := ⌈(m:ℝ) - 2*v*x⌉₊ + 1

/-- Finite estimate in terms of the unscaled window x, where δ=(x/m)^2. -/
theorem estimate (hz : 0 < Z) (hc : 0 < c)
    (support : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s)
    (hm : (2:ℝ) ≤ m) (hZ : Z ≤ m) (hl : 1 ≤ log m)
    (hv : 0 ≤ v) (hva : v^2 = c*A) (hh : 0 ≤ H)
    (hx : 1 ≤ x) (small : 2*v*x ≤ m)
    (margin : H*(2*v*x) ≤ (B-A)*m)
    (hn : (1/2)*log m + 2*log 2*v*x ≤ log 4*m)
    (hb : (1/2)*log m + 2*log 2*v*x ≤ b*m)
    (ordinary : ((comps m (quota m v x)).card : ℝ) ≤
      2 * (2:ℝ)^(m+quota m v x) / sqrt m)
    (unusual : ((rare m H B).card : ℝ) ≤ 2 * (4:ℝ)^m * exp (-b*m)) :
    countLog Z h m ((x/m)^2) ≤ core m v x + log m + log (221 * log m) := by
  let K := quota m v x
  have hm' : (0:ℝ) < m := by linarith
  have hx' : 0 < x := by linarith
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
  have hD : 1 ≤ x/m * m := by rw [div_mul_cancel₀ _ hm'.ne']; exact hx
  have hprice : (m:ℝ)+1-K ≤ 2*v*(x/m)*m := by
    rw [mul_assoc,div_mul_cancel₀ _ hm'.ne']
    exact hdef
  have cov := meshCover hm hz hZ hc hva support hD hk hkm hh hmargin hprice
  exact rawEstimate hz cov hm hl (by unfold core; linarith only [hn])
    hku hb ordinary unusual

#print axioms estimate
end U6
end ArcCost.Endpoint
