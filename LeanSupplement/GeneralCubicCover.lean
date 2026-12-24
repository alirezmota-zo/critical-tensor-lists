import GeneralCubicBackup
import GeneralCubicBand
import GeneralCubicTrim
open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000
open GridParams
theorem trimmedNetGeneral {B : ℝ} (hB : 1 ≤ B) {Z c D : ℝ} {h : ℝ → ℝ} (hz : 0 < Z)
    (q : GridParams c D 1)
    (hh : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+D*s^3 ≤ h s) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^3 ≤ B*(m:ℝ)^2 →
      ∃ (L : Type) (_ : Fintype L), Nonempty (Cover m L Z ((x/m)^2) h) ∧
        (Fintype.card L:ℝ) ≤ tightCount m c D J x * (J*m/sqrt x) := by
  obtain ⟨w,hw,fine⟩ := q.fine_width
  let meshB := (2*B+2*B^2)*(Z/backupScale w c)+2
  have hc := q.hc
  have ha := q.ha
  have jpos := q.stepPay_pos
  have pb := q.ceilPay_pos
  have hp : 0 < 2*sqrt (3*c) := by positivity
  let t := min 1 (min ((1/2)/(2*sqrt (3*c)))
    (min (sqrt (qa c)/ceilPay c D 1) ((c*(w/24)/4)/(2*sqrt (3*c)))))
  have ht : 0 < t := by unfold t; positivity
  let E₀ := max 1 ((1+B)/t)
  have hE1 : 1 ≤ E₀ := le_max_left _ _
  have hE0 : 0 < E₀ := by linarith
  let J := max (stepPay c D + E₀) (netFactor Z c D+meshB)
  refine ⟨J,lt_of_lt_of_le (show 0 < stepPay c D + E₀ by positivity) (le_max_left _ _),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),Refined.thinGeneral (B:=B) ht] with m hm hmt x hx h5
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hx' := zero_lt_one.trans_le hx
  let ε := min 1 (E₀/(1+x^2/m))
  have he0 : 0 < ε := lt_min one_pos (by positivity)
  have he1 : ε ≤ 1 := min_le_left _ _
  have helo : 1/(1+x^2/m) ≤ ε := by
    apply le_min
    · exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
    · exact div_le_div_of_nonneg_right hE1 (by positivity)
  have he : ε*(x^2/m) ≤ E₀ := by
    calc
      _ ≤ (E₀/(1+x^2/m))*(x^2/m) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ _ := by rw [div_mul_eq_mul_div]; apply (div_le_iff₀ (by positivity)).2; linarith only [hE0]
  have p : GridParams c D ε := ⟨q.hc,q.hd,q.ha,q.hac,q.hk,he0⟩
  have dsmall := hmt x hx h5
  have ht1 : t ≤ 1 := min_le_left _ _
  have d1 := dsmall.trans ht1
  have dysmall : (x/m)*(x^2/m) ≤ B := CriticalCubicWindow.cubic_reserve hm' h5
  have hEpay : 1+B ≤ t*E₀ := by
    have h := mul_le_mul_of_nonneg_left (le_max_right 1 ((1+B)/t)) ht.le
    have e : t*((1+B)/t)=1+B := by field_simp
    unfold E₀
    linarith only [h,e]
  have key : x/m ≤ t*ε := by
    unfold ε
    rw [mul_min_of_nonneg _ _ ht.le, mul_one]
    refine le_min dsmall ?_
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_add,mul_one]
    linarith only [d1,dysmall,hEpay]
  have small := dsmall
  unfold t at small
  simp only [le_min_iff] at small
  have hxm := (div_le_one hm').mp small.1
  have e := (le_div_iff₀ hp).mp small.2.1
  have lim : 2*x*sqrt (3*c) ≤ (m:ℝ)/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hm'] at e
    linarith only [e]
  have left : ceilPay c D ε*(x/m) ≤ sqrt (qa c) := by
    have a : ceilPay c D ε ≤ ceilPay c D 1 := add_le_add le_rfl he1
    refine (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ x/m)).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ pb).mp small.2.2.1
  have right : 2*sqrt (3*c)*(x/m) ≤ c*(w*ε/24)/4 := by
    have hlim : t ≤ (c*(w/24)/4)/(2*sqrt (3*c)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh := key.trans (mul_le_mul_of_nonneg_right hlim he0.le)
    have ht' := (le_div_iff₀ hp).mp hlim
    calc
      _ ≤ 2*sqrt (3*c)*(t*ε) := mul_le_mul_of_nonneg_left key hp.le
      _ = (t*(2*sqrt (3*c)))*ε := by ring
      _ ≤ (c*(w/24)/4)*ε := mul_le_mul_of_nonneg_right ht' he0.le
      _ = _ := by ring
  obtain ⟨C,σ,T,bk,hs,hC⟩ := trimBackupGeneral hB hz hc hw hx hxm h5 helo he1
  refine p.trimBuildGeneral hz ⟨hm,hx,hxm,lim,left⟩ hh (mul_pos hw he0)
    (fun _ ht => p.trimFine hw (fine _ le_rfl) he1 ht) right bk hs
    (le_trans (by linarith only [he] : stepPay c D+ε*(x^2/m) ≤ stepPay c D+E₀) (le_max_left _ _)) ?_
  refine (add_le_add le_rfl hC).trans ?_
  rw [← add_div,← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    hm'.le) (sqrt_nonneg _)

theorem critCoverGeneral {B : ℝ} (hB : 1 ≤ B) (p : Physical) (hk : p.κ = 2) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^3 ≤ B*(m:ℝ)^2 →
      ∃ (L : Type) (_ : Fintype L), Nonempty (Cover m L p.Z ((x/m)^2) p.h) ∧
        (Fintype.card L:ℝ) ≤ tightCount m p.c6 (physicalD p) J x * (J*m/sqrt x) := by
  obtain ⟨ha,ha',hcu,_⟩ := params p.c6_pos (physicalD_lt p hk).le
  exact trimmedNetGeneral hB p.Z_pos ⟨p.c6_pos,physicalD_pos p,ha,ha',hcu,one_pos⟩
    (arcThird_lower p hk)
#print axioms critCoverGeneral
end ArcCost.Endpoint.MD
end
