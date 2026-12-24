import CubicLower
import GeneralCubicBand
open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.MD
open CritLow
set_option maxHeartbeats 2300000
def cubicLossGeneral (g b C B : ℝ) := (g*(2*b+1)*2*B+2*C*B/b)/b^2

lemma priceReserveGeneral {m x c D z b g v q C B : ℝ} (hB : 1 ≤ B)
    (hm : 0 < m) (hx : 1 ≤ x) (hr : x^3 ≤ B*m^2)
    (hc : 0 < c) (hg : 0 < g) (hb : 0 < b) (heq : b = base c)
    (hg' : g = coeff c D) (hC : 0 < C)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hsub : v^2*x ≤ 4) (hq : b*(m/x) ≤ q)
    (hz : z = g-cubicLossGeneral g b C B/(x^2/m)) :
    z*(b+v)^2 ≤ reward c D - 2*(C/q) := by
  have hp : 0 < x := by linarith
  have hqp : 0 < q := lt_of_lt_of_le (by positivity) hq
  let Y := x^2/m
  have hY : 0 < Y := by unfold Y; positivity
  have hY2 : Y^2 ≤ B*x := by
    unfold Y
    rw [div_pow,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hr hp.le]
  have h1 : v*Y ≤ 2*B := by
    have hh : (v*Y)^2 ≤ 4*B := by
      rw [mul_pow]
      calc
        _ ≤ v^2*(B*x) := mul_le_mul_of_nonneg_left hY2 (sq_nonneg v)
        _ = B*(v^2*x) := by ring
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hsub (show 0 ≤ B by linarith)]
    have hh' : (v*Y)^2 ≤ (2*B)^2 := by nlinarith only [hh,sq_nonneg (B-1),hB]
    exact le_of_sq_le_sq hh' (by linarith)
  have h2 : (C/q)*Y ≤ C*B/b := by
    apply (le_div_iff₀ hb).2
    have hy : b*Y ≤ B*q := by
      have hx' : Y ≤ B*(m/x) := by
        unfold Y
        rw [← mul_div_assoc]
        apply (le_div_iff₀ hp).2
        rw [div_mul_eq_mul_div,div_le_iff₀ hm]
        simpa [pow_succ, pow_two,mul_assoc] using hr
      calc
        _ ≤ b*(B*(m/x)) := mul_le_mul_of_nonneg_left hx' hb.le
        _ = B*(b*(m/x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hq (by linarith)
    have hh : Y/q*b ≤ B := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hqp).2 (by simpa [mul_comm] using hy)
    calc
      _ = C*(Y/q*b) := by ring
      _ ≤ C*B := mul_le_mul_of_nonneg_left hh hC.le
      _ = C*B := by ring
  have hv2 : v^2 ≤ v := by nlinarith only [hv,hv']
  have here : g*((b+v)^2-b^2)*Y ≤ g*(2*b+1)*2*B := by
    calc
      _ ≤ g*((2*b+1)*v)*Y := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hv2]) hg.le) hY.le
      _ = g*(2*b+1)*(v*Y) := by ring
      _ ≤ g*(2*b+1)*(2*B) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have pay : g*(2*b+1)*2*B+2*C*B/b ≤ cubicLossGeneral g b C B*(b+v)^2 := by
    calc
      _ = cubicLossGeneral g b C B * b^2 := (div_mul_cancel₀ _ (by positivity : b^2 ≠ 0)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by gcongr; linarith only [hv])
        (by unfold cubicLossGeneral; positivity)
  rw [hz,←baseReward hc D,←heq,←hg']
  apply le_of_mul_le_mul_right _ hY
  change (g-cubicLossGeneral g b C B/Y)*(b+v)^2*Y ≤ (g*b^2-2*(C/q))*Y
  rw [mul_right_comm (g-cubicLossGeneral g b C B/Y),sub_mul,div_mul_cancel₀ _ hY.ne']
  have h2' : 2*(C/q)*Y ≤ 2*C*B/b := by
    calc
      _ = 2*((C/q)*Y) := by ring
      _ ≤ 2*(C*B/b) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = _ := by ring
  have main : g*((b+v)^2-b^2)*Y+2*(C/q)*Y ≤ cubicLossGeneral g b C B*(b+v)^2 := by
    linarith only [pay,here,h2']
  calc
    _ = g*b^2*Y - 2*(C/q)*Y +
        (g*((b+v)^2-b^2)*Y+2*(C/q)*Y-cubicLossGeneral g b C B*(b+v)^2) := by ring
    _ ≤ g*b^2*Y - 2*(C/q)*Y := by linarith only [main]
    _ = _ := by ring

theorem critLowerGeneral {B : ℝ} (hB : 1 ≤ B) (p : Physical) (hk : p.κ = 2) :
    ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^3 ≤ B*(m:ℝ)^2 →
      coeff p.c6 (physicalD p)*(x^2/m)-C ≤ Wide.err p.Z p.h p.c6 m x := by
  let b := base p.c6
  let g := coeff p.c6 (physicalD p)
  have hb : 0 < b := basePos p.c6_pos
  have hg : 0 < g := positive p hk
  have hgam : 0 < PhysScalar.gam/2 := by unfold PhysScalar.gam; norm_num
  have ha : (0:ℝ) < 1 := zero_lt_one
  obtain ⟨F,hF,ht⟩ := physicalTrialCubic p hk
  obtain ⟨Q,qok⟩ := eventually_atTop.mp ht
  obtain ⟨r,_,clearR⟩ := clearAbove p.c6
  obtain ⟨K,hK,dens⟩ := dense p.c6 ha hb hgam
  let δ := b / max 1 (max Q r)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨4/b + cubicLossGeneral g b F B + log K + log 2,?_⟩
  filter_upwards [Refined.thinGeneral (B:=B) hd, Refined.thinGeneral (B:=B) (show 0 < (1:ℝ) by norm_num),eventually_gt_atTop (0:ℕ)] with m hprice hthin hm x hx hr
  have mp : (0:ℝ) < m := by positivity
  have xp := zero_lt_one.trans_le hx
  have yp : 0 < x^2/m := by positivity
  have hu := (div_le_one mp).mp (hthin x hx hr)
  have hh := hprice x hx hr
  have hq : max Q r ≤ b*(m/x) := by
    unfold δ at hh
    have hmax : 0 < max 1 (max Q r) := by positivity
    have hhh := (le_div_iff₀ hmax).mp hh
    have h' : max 1 (max Q r) ≤ b*(m/x) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ xp).2
      field_simp at hhh ⊢
      linarith only [hhh]
    exact (le_max_right _ _).trans h'
  obtain ⟨N,n,hn,hn',hN,hs,f⟩ := R6Audit.gridRetained hx hu
  obtain ⟨L,i,⟨C⟩,eq⟩ := Nat.sInf_mem (min6 hm (p.curve6 hk) (show 0 < (x/m)^2 by positivity))
  let z := g - cubicLossGeneral g b F B / (x^2/m)
  have cl : clear p.c6 (b*(m/x)) := fun q hq' => clearR q ((le_max_right Q _).trans (hq.trans hq'))
  have reserve : ∀ q : ℝ, b*(m/x) ≤ q → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      u^2*x ≤ 4*(1:ℝ)^2 → z*(b+u)^2 ≤ reward p.c6 (physicalD p)-2*(F/q) := by
    intro q hq' u hu0 hu1 hsub
    exact priceReserveGeneral hB mp hx hr p.c6_pos hg hb rfl rfl hF hu0 hu1 (by simpa using hsub) hq' rfl
  have t := varyingGridCubic (fun q => F/q) C p.Z_pos mp xp hb ha reserve (baseSq p.c6_pos) hn hn' hK f
    (dens hN (div_pos mp xp) cl) (fun q hq' => qok q ((le_max_left _ r).trans (hq.trans hq')))
  have zz : z*(x^2/m) = g*(x^2/m)-cubicLossGeneral g b F B := by
    unfold z
    rw [sub_mul,div_mul_cancel₀ _ yp.ne']
  rw [zz,one_pow,mul_one] at t
  rw [log_div mp.ne' xp.ne'] at hs
  unfold Wide.err countLog center6
  rw [eq,show rate6 p.c6 = 2*b by unfold b rate6 base; ring]
  change g*(x^2/m) - _ ≤ _
  linarith only [t,hs]

#print axioms critLowerGeneral
end ArcCost.Endpoint.MD
end
