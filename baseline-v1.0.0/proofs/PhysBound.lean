import PhysControl
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2500000
variable {c D ε R J x σ τ : ℝ} {m K : ℕ}

lemma translate (k : Fin m → ℕ) (c x σ τ : ℝ) (K : ℕ) :
    charge m K (τ-2*qa c*σ) ((c-qa c)*σ) x k =
      τ*(x/m)*(1-radius m K)+σ*(x/m*score m K c k) -
        varPay (τ-2*qa c*σ) ((c-qa c)*σ)*(x^2/m) := by
  unfold charge radius score atom
  ring

lemma scoreExact (hm : 0 < m) (hc : 0 < c) (ha : 0 < qa c) (ha' : qa c < c)
    (k : Fin m → ℕ) (low : speed m K c k < bStar c) :
    x/m*score m K c k = x*((bStar c)^2-(speed m K c k)^2) := by
  have mp : 0 < (m:ℝ) := by positivity
  have q0 : 0 ≤ Wide.Q k := sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ atom m K c k/m := by
    have := sub_pos.mpr ha'
    unfold atom
    positivity
  have h : speed m K c k = sqrt (atom m K c k/m) := by
    unfold speed at low ⊢
    unfold bStar at low
    exact min_eq_right (lt_of_not_ge (fun u => (ne_of_lt low) (min_eq_left u))).le
  rw [bSq hc,h,sq_sqrt hp]
  unfold score
  field_simp

namespace Fit
variable (p : Fit c D ε R)
include p

lemma admissible (q : Small c D ε R (x/m) (x^2/m))
    (hm : 0 < m) (hx : 1 ≤ x) (hj : J*(1+x/sqrt m) ≤ ε*(x^2/m)) :
    dominates m c D ε J x R ε (center c D ε x (x^2/m)) (-(tilt c ε)) (tilt c ε)
      (αRare c ε) (βRare c ε) := by
  intro K f hf
  let k := fun i => (f i).val
  let v := speed m K c k
  let Y := x^2/(m:ℝ)
  have hy : Y = x/m*x := by unfold Y; ring
  have xp := zero_lt_one.trans_le hx
  have yp : 0 < Y := zero_lt_one.trans_le q.large
  have stop : 2*x*v - payBack c D ε v*Y - J*(1+x/sqrt m) ≤ radius m K :=
    (mem_filter.mp hf).2
  have minV : sqrt (qa c) ≤ v := p.toGridParams.speed_lower hm K k
  have vp : 0 < v := (sqrt_pos.2 p.ha).trans_le minV
  have baseV : v ≤ bStar c := min_le_left _ _
  have gain : 2*x*v - (payBack c D ε v+ε)*Y ≤ radius m K := by
    change J*(1+x/sqrt m) ≤ ε*Y at hj
    linarith only [hj,stop]
  have hr : 0 ≤ radius m K := by
    have a := p.toGridParams.pay_upper minV
    have b := (mul_le_mul_of_nonneg_right q.side xp.le)
    rw [mul_assoc,←hy] at b
    linarith only [gain,b,mul_le_mul_of_nonneg_right a yp.le,
      mul_le_mul_of_nonneg_right minV xp.le,mul_pos vp xp]
  by_cases common : center c D ε x Y ≤ radius m K
  · exact Or.inl (p.common yp.le common)
  right
  have high := lt_of_not_ge common
  by_cases near : localV c ε ≤ v
  · left
    have eq : payBack c D ε v+ε ≤ refund c D ε := by
      unfold refund payBack
      have hk := p.hk
      have hl := p.lv
      gcongr
    have st : 2*x*v-refund c D ε*Y ≤ radius m K :=
      (sub_le_sub_left (mul_le_mul_of_nonneg_right eq yp.le) _).trans gain
    have h := p.near q xp hy near baseV st
      (scoreExact hm p.hc p.ha p.toGridParams.ac k) high
    have a := translate k c x (scale c ε) (drift c ε) K
    rw [show drift c ε-2*qa c*scale c ε = -(tilt c ε) by unfold drift; ring,
      show (c-qa c)*scale c ε = tilt c ε by unfold tilt; ring] at a
    exact h.trans_eq a.symm
  · right
    have lt := lt_of_not_ge near
    have h := p.distant q xp hy hr vp.le lt
      (scoreExact hm p.hc p.ha p.toGridParams.ac k (lt.trans p.ltBase)) high
    have a := translate k c x (rare c ε) 0 K
    rw [zero_sub,zero_mul,zero_mul,zero_add] at a
    exact h.trans_eq a.symm

lemma ready {X : ℕ → ℝ} (g : Regime X) :
    ∀ᶠ m : ℕ in atTop, Small c D ε R (X m/m) ((X m)^2/m) := by
  have vanish (A : ℝ) : Tendsto (fun m : ℕ => A*(X m/m)) atTop (𝓝 0) := by
    simpa using g.small.const_mul A
  have l := (vanish (ceilPay c D ε+ε)).eventually_lt_const (sqrt_pos.2 p.ha)
  have s := (vanish |drift c ε|).eventually_lt_const p.he
  have f := (vanish (|drift c ε| *(1+refund c D ε))).eventually_lt_const
    (show 0 < margin c D ε R from sub_pos.mpr p.slack)
  have r := (vanish (varPay (αRare c ε) (βRare c ε))).eventually_lt_const zero_lt_one
  filter_upwards [l,s,f,r,g.large.eventually (eventually_ge_atTop 1),g.positive,
    eventually_gt_atTop 0] with m a b h d e hx hm
  refine ⟨e,div_pos (zero_lt_one.trans_le hx) (by positivity),a.le,b.le,?_,d.le⟩
  rw [mul_right_comm]
  exact h.le

lemma reserve {X : ℕ → ℝ} (g : Regime X) (hJ : 0 < J) :
    ∀ᶠ m : ℕ in atTop, J*(1+X m/sqrt m) ≤ ε*((X m)^2/m) := by
  have he := p.he
  filter_upwards [g.large.eventually (eventually_ge_atTop ((2*J/ε)^2)),
      g.large.eventually (eventually_ge_atTop 1),g.positive,eventually_gt_atTop 0]
      with m a b hx hm
  let y := X m/sqrt m
  have hp : 0 < (m:ℝ) := by positivity
  have yp : 0 < y := div_pos (zero_lt_one.trans_le hx) (sqrt_pos.mpr hp)
  have sq : y^2=(X m)^2/m := by unfold y; rw [div_pow,Real.sq_sqrt hp.le]
  have e : 2*J/ε ≤ y := by
    apply le_of_sq_le_sq _ yp.le
    exact a.trans_eq sq.symm
  have q : 1 ≤ y := by nlinarith only [yp,b,sq]
  change J*(1+y) ≤ _
  rw [← sq]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp e) yp.le,
    mul_le_mul_of_nonneg_left q hJ.le]

end Fit
end ArcCost.Endpoint.MD
end
