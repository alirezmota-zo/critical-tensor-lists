import PhysUpper
import PhysCover
import PhysScalar
import PhysArc
import PhysInverse

open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 1800000

theorem law {Z c D : ℝ} {h : ℝ → ℝ}
    (hc : 0 < c) (hd : 0 < D) (hD : D ≤ c^2/2)
    (lower : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+D*s^3 ≤ h s)
    (upper : ∀ d : ℝ, D < d → ∃ z : ℝ, 0 < z ∧ z ≤ Z ∧
      ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+d*s^3)
    (X : ℕ → ℝ) (g : Regime X) :
    Tendsto (fun m => dev Z h c m (X m)) atTop (𝓝 (coeff c D)) := by
  obtain ⟨w,hw,hwZ,uw⟩ := upper (D+1) (by linarith)
  have H : Curved6 Z c h := by
    refine ⟨hw.trans_le hwZ,hc,?_,?_⟩
    · intro s hs hs'
      exact (le_add_of_nonneg_right (by positivity)).trans (lower s hs hs')
    intro C hC
    have hd' : 0 < D+1 := by positivity
    refine ⟨min w ((C-c)/(D+1)),lt_min hw (div_pos (sub_pos.mpr hC) hd'),?_⟩
    intro s hs
    obtain ⟨l,u⟩ := le_min_iff.mp hs.2
    refine (uw s ⟨hs.1,l⟩).trans ?_
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hd').mp u) (sq_nonneg s)]
  apply tendsto_order.2
  constructor
  · intro R hR
    have ct : ContinuousAt (fun d => coeff c d) D := by unfold coeff; fun_prop
    obtain ⟨d,hdR,hdD⟩ := ((ct.eventually (lt_mem_nhds hR)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi D))).and (self_mem_nhdsWithin (s := Set.Ioi D) (a := D))
        |>.exists
    obtain ⟨r,hr,hr'⟩ := exists_between (show R < coeff c d from hdR)
    obtain ⟨z,hz,hzZ,hu⟩ := upper d hdD
    have sc : ScalarLaw Z c d h := fun _ he => scalar hc (hd.trans hdD) hz hzZ hu he
    filter_upwards [lowerBound H sc g hr'] with m hm
    exact hr.trans_le hm
  · intro R hR
    obtain ⟨r,hr,hr'⟩ := exists_between hR
    obtain ⟨ha,ha',hk,_⟩ := params hc hD
    have net := upperNet H.length hc hd hD ha ha' hk lower
    filter_upwards [upperBound H.length hc hd ha ha' hk net g hr] with m hm
    exact hm.trans_lt hr'

theorem physical (p : Physical) (hk : p.κ = 2) (X : ℕ → ℝ) (g : Regime X) :
    Tendsto (fun m => dev p.Z p.h p.c6 m (X m)) atTop (𝓝 (coeff p.c6 (physicalD p))) := by
  obtain ⟨hd,hD,lo,hi⟩ := arcData p hk
  exact law p.c6_pos hd hD.le lo hi X g

theorem positive (p : Physical) (hk : p.κ = 2) : 0 < coeff p.c6 (physicalD p) :=
  (params p.c6_pos (physicalD_lt p hk).le).2.2.2

theorem sharp (p : Physical) (hk : p.κ = 2) {X : ℕ → ℝ} (g : Regime X) :
    Tendsto (fun m => Wide.err p.Z p.h p.c6 m (X m)) atTop atTop := by
  refine ((physical p hk X g).pos_mul_atTop (positive p hk) g.large).congr' ?_
  filter_upwards [g.positive,eventually_gt_atTop 0] with m hx hm
  have xp := zero_lt_one.trans_le hx
  exact div_mul_cancel₀ _ (by positivity : (X m)^2/(m:ℝ) ≠ 0)

#print axioms law
#print axioms physical
#print axioms sharp
end ArcCost.Endpoint.MD
end
