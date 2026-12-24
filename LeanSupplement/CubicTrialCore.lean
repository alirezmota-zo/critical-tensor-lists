import PhysScalar
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.PhysScalar
set_option maxHeartbeats 2000000

def powerPhi (T : ℝ → ℝ) (c D v S : ℝ) := phi c D v S+v^3*T S
def powerG (T : ℝ → ℝ) (c D v S : ℝ) := exp (-powerPhi T c D v S)
def powerTail (T : ℝ → ℝ) (c D q R s : ℝ) :=
  powerG T c D q⁻¹ (min (q*s) R)-powerG T c D q⁻¹ R

lemma exp_square_loss {e t : ℝ} (he : -u ≤ e) (ht : 0 ≤ t) :
    (exp (-e)-1)^2-(exp (-(e+t))-1)^2 ≤ 4*t := by
  have hE : exp (-e) ≤ 2 := by
    rw [← exp_log (by norm_num : (0:ℝ)<2)]
    exact exp_le_exp.mpr (by unfold u at he; linarith)
  have ha : exp (-(e+t)) ≤ exp (-e) := exp_le_exp.mpr (by linarith)
  have hd : exp (-e)-exp (-(e+t)) ≤ 2*t := by
    rw [show -(e+t)= -e + -t by ring, exp_add, ← mul_one_sub]
    have hh : 1-exp (-t) ≤ t := by linarith only [Real.add_one_le_exp (-t)]
    exact (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hE ht)
  have hprod := mul_le_mul_of_nonneg_left (show exp (-e)+exp (-(e+t))-2 ≤ 2 by
    linarith only [hE,ha]) (sub_nonneg.mpr ha)
  nlinarith only [hprod,hd]

lemma powerG_anti {c D S U H v : ℝ} {T : ℝ → ℝ}
    (b : Box c D S U H) (hv : 0 ≤ v) (hH : 1 ≤ H)
    (ht : v*H ≤ 1/1000000) (hs : S ≤ U) (hT : T S ≤ T U) :
    powerG T c D v U ≤ powerG T c D v S := by
  have hh := exp_le_exp.mp (G_anti b hv hH ht hs)
  apply exp_le_exp.mpr
  unfold powerPhi
  linarith only [hh,mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ v^3)]

def baseE (c D v S U : ℝ) :=
  2*(v*k c S)*w c v S U + (v*k c S)^2 + remB c D v S U

structure PowerReady (T : ℝ → ℝ) (c D A z q R H : ℝ) : Prop where
  old : Ready c D 1 z q R H
  Tnonneg : ∀ S, 0 ≤ S → 0 ≤ T S
  Tmono : MonotoneOn T (Set.Ici 0)
  Tcont : Continuous T
  grow : ∀ S U, 0 ≤ S → S ≤ U → U ≤ S+2 → T U ≤ 17/16*T S
  localBox : ∀ S U, 0 ≤ S → S ≤ U → U ≤ R → U ≤ S+2 →
    ∃ H' : ℝ, 1 ≤ H' ∧ q⁻¹*H' ≤ 1/1000000 ∧ Box c D S U H' ∧
      2*(500*H'^3+A*S^4) ≤ T S
  farSmall : 500*(q⁻¹*H)^3 + 5*q⁻¹^3*T R + A*q⁻¹^3*R^4 ≤ gam/8192
  massSmall : q⁻¹^3*(T 0+1) ≤ 1
  qLarge : exp 2 ≤ q
  Apos : 0 ≤ A

variable {T : ℝ → ℝ} {c D A z q R H : ℝ}

lemma PowerReady.gap (a : PowerReady T c D A z q R H)
    {S U : ℝ} (hs : 0 ≤ S) (hSU : S ≤ U) (hUR : U ≤ R) :
    baseE c D q⁻¹ S U + q⁻¹^3*(-2*T S+T U) -
      (exp (-(powerPhi T c D q⁻¹ U-powerPhi T c D q⁻¹ S-u))-1)^2
      + A*q⁻¹^3*S^4 ≤ -(gam/2)*min 1 ((w c q⁻¹ S U)^2) := by
  let v := q⁻¹
  let η := phi c D v U-phi c D v S-u
  let θ := v^3*(T U-T S)
  have hv : 0 ≤ v := inv_nonneg.mpr a.old.hq.le
  have hv3 : 0 ≤ v^3 := by positivity
  have hT := a.Tmono hs (hs.trans hSU) hSU
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have box := a.old.box S U hs (hSU.trans hUR) (hs.trans hSU) hUR
  have hphi := exp_le_exp.mp (G_anti box hv a.old.hH a.old.ht hSU)
  have hη : -u ≤ η := by unfold η; linarith only [hphi]
  have hLoss := exp_square_loss hη hθ
  have etaEq : powerPhi T c D v U-powerPhi T c D v S-u=η+θ := by
    unfold powerPhi η θ; ring
  rw [etaEq]
  change baseE c D v S U + v^3*(-2*T S+T U) - (exp (-(η+θ))-1)^2 + A*v^3*S^4 ≤ -(gam/2)*min 1 ((w c v S U)^2)
  rcases le_total |w c v S U| (1/64:ℝ) with hnear|hfar
  · have hU : U ≤ S+2 := by
      have hu : u ≤ 1 := by unfold u; linarith only [log_two_lt_d9]
      have hk := abs_le.mp (lin_bnd hv box.k0)
      have hp := abs_le.mp (lin_bnd hv box.p0)
      have hw := (abs_le.mp hnear).2
      unfold w at hw
      linarith only [hu,hk.2,hp.1,hw,a.old.ht]
    obtain ⟨H',hH',ht',b',hpay⟩ := a.localBox S U hs hSU hUR hU
    have hgap := box_gap b' hv hH' ht'
    have hgrow := a.grow S U hs hSU hU
    have hshift := mul_le_mul_of_nonneg_left hgrow hv3
    have hpay' := mul_le_mul_of_nonneg_left hpay hv3
    have hT0 := mul_nonneg hv3 (a.Tnonneg S hs)
    unfold θ at hLoss
    change baseE c D v S U-(exp (-η)-1)^2 ≤ 500*(v*H')^3-gam*min 1 ((w c v S U)^2) at hgap
    have hh : 0 ≤ min 1 ((w c v S U)^2) := le_min zero_le_one (sq_nonneg _)
    have hgam : 0 ≤ gam := by unfold gam; norm_num
    have hg := mul_nonneg hgam hh
    unfold θ
    nlinarith only [hgap,hLoss,hshift,hpay',hT0,hg]
  · have hgap := box_gap box hv a.old.hH a.old.ht
    have hm : (1/4096:ℝ) ≤ min 1 ((w c v S U)^2) := by
      apply le_min (by norm_num)
      have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/64) hfar 2
      rw [sq_abs] at g
      norm_num at g ⊢
      exact g
    have hs' := a.Tnonneg S hs
    have hU' := a.Tmono (hs.trans hSU) (hs.trans (hSU.trans hUR)) hUR
    have hpow := pow_le_pow_left₀ hs (hSU.trans hUR) 4
    have hA := mul_le_mul_of_nonneg_left hpow (mul_nonneg a.Apos hv3)
    have hT' := mul_le_mul_of_nonneg_left hU' hv3
    have hS := mul_nonneg hv3 hs'
    have hsmall := a.farSmall
    have hgam : 0 ≤ gam := by unfold gam; norm_num
    have hg := mul_le_mul_of_nonneg_left hm hgam
    unfold θ at hLoss
    change baseE c D v S U-(exp (-η)-1)^2 ≤ 500*(v*H)^3-gam*min 1 ((w c v S U)^2) at hgap
    unfold θ
    nlinarith only [hgap,hLoss,hsmall,hA,hT',hS,hg]

#print axioms exp_square_loss
#print axioms powerG_anti
#print axioms PowerReady.gap
end ArcCost.Endpoint.MD.PhysScalar
end
