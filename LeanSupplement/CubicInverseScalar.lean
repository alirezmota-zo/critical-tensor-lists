import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Real
noncomputable section
namespace CriticalCubicInverse

def A1 (r a : ℝ) := a/r^2
def A2 (r : ℝ) := (2+|log r|)/2+1
def X (r a s m J : ℝ) :=
  (s+A1 r a*s^2/m-log (s/r)/2+J)/r
def diffBound (r a B : ℝ) := 5/(2*r^2)*(A1 r a*B+A2 r*(B+1))
def cubeBound (r B : ℝ) := max 1 ((3/(2*r))^3*B)

lemma log_abs {s r : ℝ} (hs : 1 ≤ s) (hr : 0 < r) :
    |log (s/r)| ≤ (2+|log r|)*sqrt s := by
  have hsp : 0 < s := by linarith
  have hsq : 0 < sqrt s := sqrt_pos_of_pos hsp
  have hs1 : 1 ≤ sqrt s := one_le_sqrt.mpr hs
  have hl := Real.log_le_sub_one_of_pos hsq
  have hlog : log s ≤ 2*sqrt s := by
    calc
      log s = log ((sqrt s)^2) := by rw [sq_sqrt hsp.le]
      _ = 2*log (sqrt s) := by norm_num [log_pow]
      _ ≤ _ := by linarith only [hl]
  rw [log_div hsp.ne' hr.ne']
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg (Real.log_nonneg hs)]
  linarith only [hlog,mul_le_mul_of_nonneg_left hs1 (abs_nonneg (log r))]

lemma probeBounds {r a s m B J : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hm : 0 < m)
    (hs : 1 ≤ s) (hB : 1 ≤ B) (hc : s^3 ≤ B*m^2)
    (hJ : J^2 ≤ s) (hsr : 2*r ≤ s)
    (hsmall : 4*A1 r a*(s/m) ≤ 1) (hlarge : (4*A2 r)^2 ≤ s) :
    1 ≤ X r a s m J ∧ (X r a s m J)^3 ≤ cubeBound r B*m^2 ∧
    |((X r a s m J)^2-(s/r)^2)/m| ≤ diffBound r a B ∧
    |log (X r a s m J)-log (s/r)| ≤ 1 := by
  let y := X r a s m J
  have hp : 0 < s := by linarith
  have hA1 : 0 ≤ A1 r a := by unfold A1; positivity
  have hA2 : 0 < A2 r := by unfold A2; positivity
  have hJ' : |J| ≤ sqrt s := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rwa [sq_abs,sq_sqrt hp.le]
  have hde : r*y-s = A1 r a*s^2/m-log (s/r)/2+J := by
    unfold y X
    field_simp
    ring
  have hdelta : |r*y-s| ≤ A1 r a*s^2/m+A2 r*sqrt s := by
    rw [hde]
    refine (abs_add_le ..).trans ((add_le_add (abs_sub ..) hJ').trans ?_)
    rw [abs_of_nonneg (show 0 ≤ A1 r a*s^2/m by positivity),abs_div,abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num)]
    have hl := log_abs hs hr
    unfold A2
    linarith only [hl]
  have hsmall' : A1 r a*s^2/m ≤ s/4 := by
    have h := mul_le_mul_of_nonneg_right hsmall hp.le
    calc
      _ = (4*A1 r a*(s/m)*s)/4 := by ring
      _ ≤ s/4 := by exact div_le_div_of_nonneg_right (by simpa using h) (by norm_num)
  have hlarge' : 4*A2 r ≤ sqrt s := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rwa [sq_sqrt hp.le]
  have hlarge'' : A2 r*sqrt s ≤ s/4 := by
    have h := mul_le_mul_of_nonneg_right hlarge' (sqrt_nonneg s)
    nlinarith only [h,sq_sqrt hp.le]
  have hhalf : |r*y-s| ≤ s/2 := by linarith only [hdelta,hsmall',hlarge'']
  have hylo : s/(2*r) ≤ y := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [(abs_le.mp hhalf).1]
  have hyhi : y ≤ 3*s/(2*r) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith only [(abs_le.mp hhalf).2]
  have hy1 : 1 ≤ y := ((le_div_iff₀ (by positivity)).2 (by linarith only [hsr])).trans hylo
  have hyp : 0 < y := by linarith
  have hcube : y^3 ≤ cubeBound r B*m^2 := by
    have hpow := pow_le_pow_left₀ hyp.le hyhi 3
    calc
      _ ≤ (3*s/(2*r))^3 := hpow
      _ = (3/(2*r))^3*s^3 := by ring
      _ ≤ (3/(2*r))^3*(B*m^2) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (3/(2*r))^3*B*m^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hds : |y-s/r| ≤ (A1 r a*s^2/m+A2 r*sqrt s)/r := by
    apply (le_div_iff₀ hr).2
    calc
      |y-s/r| * r = |(y-s/r)*r| := by rw [abs_mul,abs_of_pos hr]
      _ = |r*y-s| := by congr 1; field_simp
      _ ≤ _ := hdelta
  have hsum : y+s/r ≤ 5*s/(2*r) := by
    calc
      _ ≤ 3*s/(2*r)+s/r := by linarith only [hyhi]
      _ = _ := by ring
  have hroot : s*sqrt s/m ≤ B+1 := by
    have hsq : (s*sqrt s/m)^2 ≤ (B+1)^2 := by
      rw [div_pow,mul_pow,sq_sqrt hp.le]
      apply (div_le_iff₀ (sq_pos_of_pos hm)).2
      nlinarith only [hc,mul_le_mul_of_nonneg_right (show B ≤ (B+1)^2 by nlinarith) (sq_nonneg m)]
    exact le_of_sq_le_sq hsq (by linarith)
  have hratio : s^3/m^2 ≤ B := (div_le_iff₀ (sq_pos_of_pos hm)).2 hc
  have hdiff : |(y^2-(s/r)^2)/m| ≤ diffBound r a B := by
    rw [show y^2-(s/r)^2=(y-s/r)*(y+s/r) by ring,abs_div,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ y+s/r),abs_of_pos hm]
    calc
      _ ≤ ((A1 r a*s^2/m+A2 r*sqrt s)/r)*(5*s/(2*r))/m :=
        div_le_div_of_nonneg_right (mul_le_mul hds hsum (by positivity) (by positivity)) hm.le
      _ = 5/(2*r^2)*(A1 r a*(s^3/m^2)+A2 r*(s*sqrt s/m)) := by ring
      _ ≤ _ := by
        unfold diffBound
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hratio hA1) (mul_le_mul_of_nonneg_left hroot hA2.le)) (by positivity)
  have hlogs : |log y-log (s/r)| ≤ 1 := by
    have hsdiv : 0 < s/r := by positivity
    have hl := Real.strictMonoOn_log.monotoneOn (show s/(2*r)∈Set.Ioi 0 by exact div_pos hp (by positivity))
      hyp hylo
    have hyhiPos : 3*s/(2*r)>0 := by positivity
    have hh := Real.strictMonoOn_log.monotoneOn hyp (show 3*s/(2*r)∈Set.Ioi 0 from hyhiPos) hyhi
    rw [show s/(2*r)=s/r/2 by ring,log_div hsdiv.ne' (by norm_num : (2:ℝ) ≠ 0)] at hl
    rw [show 3*s/(2*r)=s/r*(3/2) by ring,log_mul hsdiv.ne' (by norm_num : (3/2:ℝ) ≠ 0)] at hh
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)
    exact abs_le.mpr ⟨by linarith only [hl,h2],by linarith only [hh,h3]⟩
  exact ⟨hy1,hcube,hdiff,hlogs⟩

#print axioms probeBounds
end CriticalCubicInverse
end
