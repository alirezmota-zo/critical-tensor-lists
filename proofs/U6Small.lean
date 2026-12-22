import U6Sharp

/-! Uniform continuation below x=1. The projective coordinate
log ((mw+x²)/(mw+2)) has range ≤ 2(1−log x) independently of m. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
namespace U6
set_option maxHeartbeats 1800000

variable {m : ℕ} {Z v u w t y x C : ℝ}

def proj (x y : ℝ) := log ((y+x^2)/(y+2))

lemma projLt (hx : 0 < x) (hx' : x ≤ 1) (hu : 0 ≤ u) (hy : u < y) :
    proj x u < proj x y := by
  have hy' := hu.trans hy.le
  apply log_lt_log (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : 1 ≤ 2-x^2 := by nlinarith
  linarith only [mul_pos (zero_lt_one.trans_le h) (sub_pos.mpr hy)]

lemma projRange (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 ≤ y) :
    proj x y - proj x 0 ≤ 2*(1-log x) := by
  have ht : proj x y ≤ 0 := by
    apply log_nonpos (by positivity)
    rw [div_le_one (by positivity)]
    nlinarith
  have he : proj x 0 = 2*log x - log 2 := by
    rw [proj,zero_add,zero_add,log_div (by positivity) (by positivity),log_pow]
    norm_num
  linarith only [ht,he,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma projDiff (hx : 0 < x) (hx' : x ≤ 1) (hu : 0 ≤ u) (hy : u ≤ y)
    (hc : 0 < C) (h : proj x y - proj x u ≤ 1/C) :
    C*(y-u) ≤ (y+x^2)*(u+2) := by
  have hy' := hu.trans hy
  have hlog := log_le_sub_one_of_pos
    (by positivity : 0 < ((u+x^2)/(u+2))/((y+x^2)/(y+2)))
  rw [log_div (by positivity) (by positivity),div_div_div_comm] at hlog
  unfold proj at h
  have hratio : 1 - ((u+x^2)/(y+x^2))/((u+2)/(y+2)) ≤ 1/C := by
    linarith only [h,hlog]
  field_simp at hratio
  have hsq : 0 ≤ 1-x^2 := by nlinarith
  linarith only [hratio,mul_nonneg hc.le (mul_nonneg (sub_nonneg.mpr hy) hsq)]

def quadConst (v : ℝ) := 3 + (1/v^2 + 2)*(1+2*v)

lemma quadConst_pos (hv : 0 < v) : 0 < quadConst v := by unfold quadConst; positivity

lemma quadBound (hv : 0 < v) (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 ≤ y) :
    (y+x^2)*(y+2) ≤ quadConst v * (y+(x-v*y)^2) := by
  have hsq : 0 ≤ 1-x^2 := by nlinarith
  have hbase : x^2 + v^2*y^2 ≤ (1+2*v)*(y+(x-v*y)^2) := by
    linarith only [hy,mul_le_mul_of_nonneg_right hx' (mul_nonneg hv.le hy),
      mul_nonneg hv.le (sq_nonneg (x-v*y))]
  have hdiag : y^2+2*x^2 ≤ (1/v^2+2)*(x^2+v^2*y^2) := by
    have he : 1/v^2*(v^2*y^2) = y^2 := by field_simp
    linarith only [he,(show 0 ≤ 1/v^2*x^2 by positivity),
      (show 0 ≤ v^2*y^2 by positivity)]
  unfold quadConst
  linarith only [hdiag,mul_nonneg hsq hy,sq_nonneg (x-v*y),
    mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 1/v^2+2)]

def tinyConst (Z v : ℝ) := Z+2+9*quadConst v

lemma tinyConst_pos (hz : 0 ≤ Z) (hv : 0 < v) : 0 < tinyConst Z v := by
  unfold tinyConst
  have := quadConst_pos hv
  positivity

lemma projRadius (hm : 0 < m) (hv : 0 < v) (hx : 0 < x) (hx' : x ≤ 1)
    (ht : 0 ≤ t) (hw : t ≤ w) (hz : w ≤ Z)
    (h : proj x (m*w) - proj x (m*t) ≤ 1/(m*tinyConst Z v)) :
    w ≤ t + radius m v (x/m) t := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hc := tinyConst_pos (ht.trans (hw.trans hz)) hv
  have ht' : 0 ≤ m*t := by positivity
  have hd := projDiff hx hx' ht' (mul_le_mul_of_nonneg_left hw hm'.le)
    (mul_pos hm' hc) h
  have htop : (m:ℝ)*t+2 ≤ m*(Z+2) := by
    linarith only [hm1,mul_le_mul_of_nonneg_left (hw.trans hz) hm'.le]
  have hmain : 9*quadConst v*(m:ℝ)^2*(w-t) ≤ quadConst v *
      (m*t+(x-v*(m*t))^2) := by
    unfold tinyConst at hd
    linarith only [hd,quadBound hv hx hx' ht',
      mul_le_mul_of_nonneg_right htop (mul_nonneg hm'.le (sub_nonneg.mpr hw))]
  have he : quadConst v*((m:ℝ)*t+(x-v*(m*t))^2) =
      9*quadConst v*(m:ℝ)^2*radius m v (x/m) t := by
    unfold radius
    field_simp
  have := quadConst_pos hv
  exact sub_le_iff_le_add'.mp (le_of_mul_le_mul_left (hmain.trans_eq he) (by positivity))

lemma tinyMesh (hm : 0 < m) (hz : 0 ≤ Z) (hv : 0 < v) (hx : 0 < x) (hx' : x ≤ 1) :
    ∃ n : ℕ, (n:ℝ) ≤ ((2*tinyConst Z v+2)*(1-log x))*m ∧
      ScaleNet m n v (x/m) Z := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl : 1 ≤ 1-log x := by linarith [log_nonpos hx.le hx']
  have hl' : 0 < 1-log x := zero_lt_one.trans_le hl
  let f (t : ℝ) := proj x (m*t)
  have hf : ContinuousOn f (Set.Icc 0 Z) := by
    have hden (y : ℝ) (hy : y ∈ Set.Icc 0 Z) : (m:ℝ)*y+2 ≠ 0 := by
      have := hy.1
      positivity
    have hnum (y : ℝ) (hy : y ∈ Set.Icc 0 Z) :
        ((m:ℝ)*y+x^2)/(m*y+2) ≠ 0 := by
      have := hy.1
      positivity
    exact ContinuousOn.log (ContinuousOn.div (by fun_prop) (by fun_prop) hden) hnum
  have hmono : StrictMonoOn f (Set.Icc 0 Z) := by
    intro u hu y _ h
    exact projLt hx hx' (mul_nonneg hm'.le hu.1) (mul_lt_mul_of_pos_left h hm')
  have hlen : f Z - f 0 ≤ 2*(1-log x) := by
    simpa only [f,mul_zero] using projRange hx hx' (mul_nonneg hm'.le hz)
  have hc := tinyConst_pos hz hv
  obtain ⟨T,hT,net⟩ := monotoneNet hz (show 0 < 1/(m*tinyConst Z v) by positivity)
    hf hmono hlen
  refine ⟨_,?_,T,hT,?_⟩
  · push_cast
    have ht := Nat.ceil_lt_add_one (show 0 ≤ 2*(1-log x)/(1/(m*tinyConst Z v)) by positivity)
    rw [div_div_eq_mul_div,div_one] at ht ⊢
    linarith only [ht,one_le_mul_of_one_le_of_one_le hl hm1]
  · intro w hw hw'
    obtain ⟨j,hj,hjump⟩ := net w hw hw'
    exact ⟨j,hj,projRadius hm hv hx hx' (hT j).1 hj hw' hjump⟩

end U6
open U6

theorem tinyUpper6 {Z c : ℝ} {h : ℝ → ℝ} (hz : 0 < Z) (hc : 0 < c)
    (support : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s) :
    ∃ R : ℝ, ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 0 < x → x ≤ 1 →
      countLog Z h m ((x/m)^2) ≤
        m*log 4 + (1/2)*log m + log (1-log x) + R := by
  obtain ⟨t,ht,_,main⟩ := adaptiveWindow hz hc (A:=1) zero_lt_one (by norm_num) support
  let v := sqrt (c*1)
  let C := 2*tinyConst Z v+2
  have hv : 0 < v := sqrt_pos_of_pos (by positivity)
  have hC : 0 < C := by unfold C; have := tinyConst_pos hz.le hv; positivity
  have tn : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨log (10*C),?_⟩
  filter_upwards [main,eventually_gt_atTop 0,
    (tn.const_mul_atTop ht).eventually (eventually_ge_atTop 1)] with m h hm htm
  intro x hx hx'
  have hlog : 0 < 1-log x := by linarith [log_nonpos hx.le hx']
  obtain ⟨n,hn,hnet⟩ := tinyMesh hm hz.le hv hx hx'
  refine (h x hx (hx'.trans htm) n (C*(1-log x)) (by positivity) hn hnet).trans ?_
  rw [← mul_assoc 10 C,log_mul (by positivity) (by positivity)]
  have hl : 0 < log 2 := log_pos (by norm_num)
  change _ - 2*log 2*v*x + _ ≤ _
  linarith only [(show 0 < 2*log 2*v*x by positivity)]

#print axioms tinyUpper6
end ArcCost.Endpoint
