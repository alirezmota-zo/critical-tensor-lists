import CubicBackup
import CubicBand
/-! Dimension-uniform physical covering in the enlarged critical window.
The quota margin and the auxiliary fine width vary with x and m, but only
one constant is charged in the ticket filter and the mesh bound. -/
open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000

open GridParams

theorem trimmedNetSmallCubic {Z c D : ℝ} {h : ℝ → ℝ} (hz : 0 < Z)
    (q : GridParams c D 1)
    (hh : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+D*s^3 ≤ h s) :
    ∃ J θ : ℝ, 0 < J ∧ 0 < θ ∧ θ ≤ 1 ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^3 ≤ θ*(m:ℝ)^2 →
      ∃ (L : Type) (_ : Fintype L), Nonempty (Cover m L Z ((x/m)^2) h) ∧
        (Fintype.card L:ℝ) ≤ tightCount m c D J x * (J*m/sqrt x) := by
  obtain ⟨w,hw,fine⟩ := q.fine_width
  let B := 4*(Z/backupScale w c)+2
  let J := max (stepPay c D + 1) (netFactor Z c D+B)
  have hc := q.hc
  have ha := q.ha
  have jpos := q.stepPay_pos
  have pb := q.ceilPay_pos
  have hp : 0 < 2*sqrt (3*c) := by positivity
  let t := min 1 (min ((1/2)/(2*sqrt (3*c)))
    (min (sqrt (qa c)/ceilPay c D 1) ((c*(w/24)/4)/(2*sqrt (3*c)))))
  have ht : 0 < t := by unfold t; positivity
  let θ := min 1 (t/2)
  have hθ : 0 < θ := lt_min one_pos (half_pos ht)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  refine ⟨J,θ,lt_of_lt_of_le (show 0 < stepPay c D + 1 by positivity) (le_max_left _ _),hθ,hθ1,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),Refined.thinCubic (half_pos ht)] with m hm hmt x hx h5
  have hband : x^3 ≤ (m:ℝ)^2 := h5.trans (by simpa using mul_le_mul_of_nonneg_right hθ1 (sq_nonneg (m:ℝ)))
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hx' := zero_lt_one.trans_le hx
  let ε := 1/(1+x^2/m)
  have he0 : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  have he : ε*(x^2/m) ≤ 1 := by
    unfold ε
    rw [div_mul_eq_mul_div,div_le_one (by positivity)]
    linarith
  have p : GridParams c D ε := ⟨q.hc,q.hd,q.ha,q.hac,q.hk,he0⟩
  have dsmall := hmt x hx hband
  have dysmall : (x/m)*(x^2/m) ≤ θ := CriticalCubicWindow.cubic_reserve hm' h5
  have key : (x/m)*(1+x^2/m) ≤ t := by
    rw [mul_add, mul_one]
    linarith only [dsmall,dysmall,show θ ≤ t/2 from min_le_right _ _]
  have small := (le_mul_of_one_le_right (by positivity : 0 ≤ x/m)
    (show 1 ≤ 1+x^2/m from le_add_of_nonneg_right (by positivity))).trans key
  unfold t at key small
  simp only [le_min_iff] at key small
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
    have a := (le_div_iff₀ hp).mp key.2.2.2
    have e : ε*(1+x^2/m) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left a he0.le,
      congrArg (fun y : ℝ => 2*sqrt (3*c)*(x/m)*y) e]
  obtain ⟨C,σ,T,bk,hs,hC⟩ := trimBackupCubic hz hc hw hx hxm hband (show ε = _ from rfl)
  refine p.trimBuild hz ⟨hm,hx,hxm,lim,left⟩ hh (mul_pos hw he0)
    (fun _ ht => p.trimFine hw (fine _ le_rfl) he1 ht) right bk hs
    (le_max_left _ _) he ?_
  refine (add_le_add le_rfl hC).trans ?_
  rw [← add_div,← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    hm'.le) (sqrt_nonneg _)

theorem critCoverSmallCubic (p : Physical) (hk : p.κ = 2) :
    ∃ J θ : ℝ, 0 < J ∧ 0 < θ ∧ θ ≤ 1 ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^3 ≤ θ*(m:ℝ)^2 →
      ∃ (L : Type) (_ : Fintype L), Nonempty (Cover m L p.Z ((x/m)^2) p.h) ∧
        (Fintype.card L:ℝ) ≤ tightCount m p.c6 (physicalD p) J x * (J*m/sqrt x) := by
  obtain ⟨ha,ha',hcu,_⟩ := params p.c6_pos (physicalD_lt p hk).le
  exact trimmedNetSmallCubic p.Z_pos ⟨p.c6_pos,physicalD_pos p,ha,ha',hcu,one_pos⟩
    (arcThird_lower p hk)

#print axioms critCoverSmallCubic
end ArcCost.Endpoint.MD
end

