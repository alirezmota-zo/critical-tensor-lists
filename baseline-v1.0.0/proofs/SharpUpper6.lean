import U6Sharp
import SharpCount6

/-! Estimates for varying thresholds. At x≥1 we use second-moment
thresholds A=3−2/x and B=3−1/x. The exceptional branches are paid
for uniformly by an exponential saving of size 1/(600x²). -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
namespace U6
set_option maxHeartbeats 1800000

variable {x v d a Z c : ℝ} {m : ℕ}

lemma logCube6 : ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^3 ≤ m →
    600*x^2*log m ≤ m := by
  have h : Tendsto (fun m : ℕ => (log m)^3 / m) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero,Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually_le_const (show (0:ℝ) < 1/600^3 by positivity),
    eventually_gt_atTop 0] with m ht hm
  intro x hx hxm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hl := log_natCast_nonneg m
  have hc : (600:ℝ)^3*(log m)^3 ≤ m := by
    linarith only [(div_le_iff₀ hm').mp ht]
  apply (pow_le_pow_iff_left₀ (by positivity) hm'.le (by decide : 3 ≠ 0)).mp
  calc
    _ = (x^3)^2*(600^3*(log m)^3) := by ring
    _ ≤ (m:ℝ)^2*m := mul_le_mul (pow_le_pow_left₀ (by positivity) hxm 2)
      hc (by positivity) (by positivity)
    _ = _ := by ring

def cubicWidth6 (d : ℝ) := 1/(1+600*d+2400*log 2*d)

lemma widthPos6 (hd : 0 < d) : 0 < cubicWidth6 d := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  unfold cubicWidth6
  positivity

lemma windowPrices6 (hv : 0 < v) (hd : v ≤ d) (hx : 1 ≤ x)
    (hl : ∀ y : ℝ, 1 ≤ y → y^3 ≤ m → 600*y^2*log m ≤ m)
    (hx' : x^3 ≤ cubicWidth6 d*m) :
    x ≤ m ∧ 2*v*x ≤ m ∧
    (300*x)*(2*v*x) ≤ ((3-1/x)-(3-2/x))*m ∧
    (1/2)*log m + 2*log 2*v*x ≤ 1/(600*x^2)*m := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hd' := hv.trans_le hd
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hi : x ≤ x^3 := le_self_pow₀ hx (by decide)
  unfold cubicWidth6 at hx'
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at hx'
  have hxm : x^3 ≤ m := by
    linarith only [hx',(show 0 ≤ d*x^3 by positivity),(show 0 ≤ log 2*d*x^3 by positivity)]
  have hdef : 600*v*x^3 ≤ m := by
    linarith only [hx',(show 0 ≤ x^3 by positivity),(show 0 ≤ log 2*d*x^3 by positivity),
      mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ x^3)]
  have hg : 2400*log 2*v*x^3 ≤ m := by
    linarith only [hx',(show 0 ≤ x^3 by positivity),(show 0 ≤ d*x^3 by positivity),
      mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ log 2*x^3)]
  refine ⟨hi.trans hxm,?_,?_,?_⟩
  · linarith only [hdef,mul_le_mul_of_nonneg_left hi hv.le,(show 0 ≤ v*x by positivity)]
  · rw [show (3-1/x)-(3-2/x) = 1/x by ring,div_mul_eq_mul_div,one_mul,le_div_iff₀ hp]
    linarith only [hdef]
  · rw [show 1/(600*x^2)*(m:ℝ) = m/(600*x^2) by ring,le_div_iff₀ (by positivity)]
    linarith only [hg,hl x hx hxm]

lemma variableRate6 (hc : 0 < c) (hx : 1 ≤ x) :
    sqrt c ≤ sqrt (c*(3-2/x)) ∧ sqrt (c*(3-2/x)) ≤ sqrt (3*c) ∧
    2*log 2*sqrt (3*c)*x ≤ 2*log 2*sqrt (c*(3-2/x))*x + 4*log 2*sqrt c := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have h1 : 1 ≤ 3-2/x := by
    have : 2/x ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  have h2 : 3-2/x ≤ 3 := sub_le_self _ (by positivity)
  have ha : sqrt c ≤ sqrt (c*(3-2/x)) :=
    sqrt_le_sqrt (le_mul_of_one_le_right hc.le h1)
  have hd : sqrt (c*(3-2/x)) ≤ sqrt (3*c) :=
    sqrt_le_sqrt ((mul_le_mul_of_nonneg_left h2 hc.le).trans_eq (mul_comm _ _))
  refine ⟨ha,hd,?_⟩
  let d := sqrt (3*c)
  let v := sqrt (c*(3-2/x))
  have hd' : d^2 = 3*c := sq_sqrt (by positivity)
  have hv' : v^2 = c*(3-2/x) := sq_sqrt (mul_nonneg hc.le (zero_le_one.trans h1))
  have hgap : (d+v)*(d-v)*x = 2*c := by
    rw [show (d+v)*(d-v) = d^2-v^2 by ring,hd',hv']
    field_simp
    ring
  have hprice : (d-v)*x ≤ 2*sqrt c := by
    have hlo : sqrt c ≤ d+v := ha.trans (le_add_of_nonneg_left (sqrt_nonneg _))
    apply le_of_mul_le_mul_left _ (sqrt_pos_of_pos hc)
    have h := mul_le_mul_of_nonneg_right hlo (mul_nonneg (sub_nonneg.mpr hd) hp.le)
    change sqrt c*((d-v)*x) ≤ (d+v)*((d-v)*x) at h
    linarith only [h,hgap,sq_sqrt hc.le]
  have hl : 0 < log 2 := log_pos (by norm_num)
  unfold d v at hprice
  linarith only [mul_le_mul_of_nonneg_left hprice hl.le]

def meshBound6 (Z a d : ℝ) := 2*(2 + d*Z + 36*(1+d)/a) + 2

lemma fixedMesh6 (hz : 0 < Z) (ha : 0 < a) (hav : a ≤ v) (hd : v ≤ d) :
    2*meshConst Z v+2 ≤ meshBound6 Z a d := by
  have hv := ha.trans_le hav
  have hd' := hv.trans_le hd
  unfold meshConst meshBound6
  gcongr

end U6
open U6

/-- No loss in the linear coefficient or the logarithmic correction,
uniformly on the cubic scale. The curvature lower bound is needed only
for arguments inside the original interval. -/
theorem exactUpper6 {Z c : ℝ} {h : ℝ → ℝ} (hz : 0 < Z) (hc : 0 < c)
    (support : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s) :
    ∃ t R : ℝ, 0 < t ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^3 ≤ t*m →
      countLog Z h m ((x/m)^2) ≤
        m*log 4 + (1/2)*log (m/x) - (2*log 2*sqrt (3*c))*x + R := by
  let C := meshBound6 Z (sqrt c) (sqrt (3*c))
  have hd : 0 < sqrt (3*c) := by positivity
  have hC : 0 < C := by unfold C meshBound6; positivity
  refine ⟨cubicWidth6 (sqrt (3*c)),log (10*C) + 4*log 2*sqrt c,widthPos6 hd,?_⟩
  filter_upwards [logCube6,eventually_gt_atTop 0] with m hl hm
  intro x hx hx'
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨ha,hdv,hgap⟩ := variableRate6 hc hx
  have hv := (sqrt_pos_of_pos hc).trans_le ha
  obtain ⟨hxm,hsmall,hmargin,hb⟩ := windowPrices6 hv hdv hx hl hx'
  have hA : 3-2/x < 3 := sub_lt_self _ (by positivity)
  have hpos : 0 ≤ 3-2/x := by
    have : 2/x ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  obtain ⟨n,hn,hnet⟩ := adaptiveMesh hz.le hv hx hxm
  have hn' : (n:ℝ) ≤ C / sqrt x * m := by
    rw [div_mul_eq_mul_div]
    apply hn.trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (fixedMesh6 hz (sqrt_pos_of_pos hc) ha hdv) hm'.le) (sqrt_nonneg _)
  have main := adaptiveEstimate hz hc support hm hv
    (sq_sqrt (mul_nonneg hc.le hpos)) hA (by positivity) hp hsmall hmargin
    hb (exactAtypical6 hx m) (by positivity) hn' hnet
  rw [← mul_div_assoc,log_div (by positivity) (by positivity),log_sqrt hp.le] at main
  rw [log_div hm'.ne' hp.ne']
  linarith only [main,hgap]

#print axioms logCube6
#print axioms windowPrices6
#print axioms variableRate6
#print axioms exactUpper6
end ArcCost.Endpoint
