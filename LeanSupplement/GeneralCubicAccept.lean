import CritAccept
import GeneralCubicBand
/-! Every trimmed composition is accepted by one of three fixed kernels.
The cap needs no score correction. The intermediate zone uses a tangent
with a bounded remainder. A steeper tilt covers all smaller speeds. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.Refined
set_option maxHeartbeats 1800000

variable {c D J x v d Y r : ℝ} {m K : ℕ}

def nearGeneral (c D J B : ℝ) : Tip :=
  ⟨1/bStar c,drift c 0,-refund c D 0,
    J+B*((spanB c D)^2/bStar c + liftB c D*spanB c D),
    -(drift c 0)*(1+J+B*(2*spanB c D+boundB c D))⟩

private lemma driftSign (hc : 0 < c) : drift c 0 ≤ 0 := by
  have h : 3*qa c ≤ c := by
    have u : 0 < 2*log 2 := by positivity
    have w : 2/3 ≤ 1/(2*log 2) := (le_div_iff₀ u).mpr (by linarith only [log_two_lt_d9])
    unfold qa
    linarith only [mul_le_mul_of_nonneg_left w hc.le]
  have hs : 0 ≤ scale c 0 := by
    simp only [scale,localV,mul_zero,add_zero,sub_zero]
    have := bp hc
    positivity
  unfold drift tilt
  linarith only [mul_le_mul_of_nonneg_left h hs]

private lemma liftSpeed (hc : 0 < c) (ha : 0 < qa c) (hk : 0 < cubic c D)
    (hv : sqrt (qa c) ≤ v) (hvb : v ≤ bStar c) :
    13*cubic c D/v^2 ≤ boundB c D ∧
    13*cubic c D/v^2 - refund c D 0 ≤ liftB c D*(bStar c-v) := by
  have hq := pow_le_pow_left₀ (sqrt_nonneg _) hv 2
  rw [sq_sqrt ha.le] at hq
  have h : 13*cubic c D/v^2 ≤ boundB c D :=
    div_le_div_of_nonneg_left (by positivity) ha hq
  refine ⟨h,?_⟩
  have vp := (sqrt_pos_of_pos ha).trans_le hv
  have hp := bp hc
  have hB : 0 ≤ boundB c D := by unfold boundB; positivity
  have e : refund c D 0 = 13*cubic c D/(bStar c)^2 := by
    simp [refund,localV,payBack]
  rw [e]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  calc
    _ = 13*cubic c D/v^2 * ((bStar c)^2-v^2) := by field_simp
    _ ≤ boundB c D * ((bStar c)^2-v^2) := mul_le_mul_of_nonneg_right h
      (sub_nonneg.mpr (pow_le_pow_left₀ vp.le hvb 2))
    _ ≤ boundB c D * (2*bStar c*(bStar c-v)) :=
      mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (bStar c-v)]) hB
    _ = _ := by unfold liftB; field_simp

private lemma nearRemainderGeneral {B : ℝ} (hc : 0 < c) (ha : 0 < qa c) (hk : 0 < cubic c D)
    (hJ : 0 < J) (hx : 0 < x) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hY : x*d = Y) (hsmall : d*Y ≤ B)
    (hv : sqrt (qa c) ≤ v) (hvb : v ≤ bStar c)
    (hnear : bStar c-v ≤ spanB c D*d)
    (hit : 2*x*v - 13*cubic c D/v^2*Y - J ≤ r) :
    2*bStar c*x - refund c D 0*Y -
      (J+B*((spanB c D)^2/bStar c + liftB c D*spanB c D)) ≤
      r + 1/bStar c*(x*((bStar c)^2-v^2)) ∧
    -(-(drift c 0)*(1+J+B*(2*spanB c D+boundB c D))) ≤
      drift c 0*d*(1-r) + 2*bStar c*drift c 0*Y := by
  have hp := bp hc
  have hB : 0 ≤ boundB c D := by unfold boundB; positivity
  have hS : 0 ≤ spanB c D := by
    unfold spanB farH Tip.U
    exact add_nonneg (div_nonneg (costTilt_nonneg _ _) (by positivity)) hB
  have hL : 0 ≤ liftB c D := by unfold liftB; positivity
  have yp : 0 ≤ Y := hY ▸ mul_nonneg hx.le hd
  obtain ⟨hb,hl⟩ := liftSpeed hc ha hk hv hvb
  have hgap := sub_nonneg.mpr hvb
  have h1 : (bStar c-v)*Y ≤ spanB c D*B := by
    linarith only [mul_le_mul_of_nonneg_right hnear yp,
      mul_le_mul_of_nonneg_left hsmall hS]
  constructor
  · have h2 : x*(bStar c-v)^2 ≤ (spanB c D)^2*B := by
      have g : x*d^2 ≤ B := by linarith only [hsmall,congrArg (fun z : ℝ => z*d) hY]
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgap hnear 2) hx.le,
        mul_le_mul_of_nonneg_left g (sq_nonneg (spanB c D))]
    have h3 : (13*cubic c D/v^2 - refund c D 0)*Y ≤ liftB c D*spanB c D*B := by
      linarith only [mul_le_mul_of_nonneg_right hl yp,mul_le_mul_of_nonneg_left h1 hL]
    have eq : 2*x*v + 1/bStar c*(x*((bStar c)^2-v^2)) =
        2*bStar c*x - x*(bStar c-v)^2/bStar c := by field_simp; ring
    have h2' : x*(bStar c-v)^2/bStar c ≤ B*((spanB c D)^2/bStar c) := by
      calc
        _ ≤ (spanB c D)^2*B/bStar c := div_le_div_of_nonneg_right h2 hp.le
        _ = _ := by ring
    have h3' : (13*cubic c D/v^2-refund c D 0)*Y ≤ B*(liftB c D*spanB c D) := by
      calc
        _ ≤ _ := h3
        _ = _ := by ring
    rw [mul_add]
    linarith only [hit,h2',h3',eq]
  · have h4 : d*(1-r) + 2*bStar c*Y ≤ 1+J+B*(2*spanB c D+boundB c D) := by
      have h5 : 2*x*v - boundB c D*Y - J ≤ r := by
        linarith only [hit,mul_le_mul_of_nonneg_right hb yp]
      linarith only [mul_le_mul_of_nonneg_left h5 hd,h1,hd1,
        mul_le_mul_of_nonneg_left hd1 hJ.le,mul_le_mul_of_nonneg_left hsmall hB,
        congrArg (fun z : ℝ => 2*v*z) hY]
    nlinarith only [mul_le_mul_of_nonpos_left h4 (driftSign hc)]

private lemma farRemainder (hc : 0 < c) (ha : 0 < qa c) (hk : 0 < cubic c D)
    (hx : 0 < x) (hd : 0 ≤ d) (hY : x*d = Y)
    (hv : sqrt (qa c) ≤ v) (hvb : v ≤ bStar c)
    (hfar : spanB c D*d ≤ bStar c-v)
    (hit : 2*x*v - 13*cubic c D/v^2*Y - J ≤ r) :
    2*bStar c*x + farH c*Y - J ≤ r + 3/bStar c*(x*((bStar c)^2-v^2)) := by
  have hp := bp hc
  have vp := (sqrt_pos_of_pos ha).trans_le hv
  have yp : 0 ≤ Y := hY ▸ mul_nonneg hx.le hd
  have hb := (liftSpeed hc ha hk hv hvb).1
  have h1 : (boundB c D+farH c)*Y ≤ x*(bStar c-v) := by
    rw [add_comm,← hY,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hfar hx.le
  have h2 : x*(bStar c-v) + 2*bStar c*x ≤
      2*x*v + 3/bStar c*(x*((bStar c)^2-v^2)) := by
    field_simp
    linarith only [hvb, mul_nonneg vp.le (sub_nonneg.mpr hvb)]
  linarith only [hit,mul_le_mul_of_nonneg_right hb yp,h1,h2]

lemma acceptsGeneral {c D J x B : ℝ} {m K : ℕ}
    (hc : 0 < c) (ha : 0 < qa c) (hb : qa c < c) (hk : 0 < cubic c D)
    (hJ : 0 < J) (hm : 0 < m) (hx : 1 ≤ x) (hd1 : x/(m:ℝ) ≤ 1) (hd3 : m*(x/(m:ℝ))^3 ≤ B)
    (f : Fin m → Fin (K+1)) (hf : f ∈ tight m K c D J x) :
    (cap c D J).accepts c x m K f ∨ (nearGeneral c D J B).accepts c x m K f ∨
      (far c J).accepts c x m K f := by
  let u := fun i => (f i).val
  let d := x/(m:ℝ)
  let Y := x^2/(m:ℝ)
  let v := trimSpeed m K c d u
  have hit : 2*x*v - 13*cubic c D/v^2*Y - J ≤ radius m K := (mem_filter.mp hf).2
  have hx' := zero_lt_one.trans_le hx
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hd : 0 ≤ d := by unfold d; positivity
  have hY : x*d = Y := by unfold d Y; ring
  have hsmall : d*Y ≤ B := by
    have e : d*Y = (m:ℝ)*(x/m)^3 := by unfold d Y; field_simp
    exact e.le.trans hd3
  have hQ : 0 ≤ trimQ d u := sum_nonneg fun _ _ => by unfold sqTrim; positivity
  have hV : (m:ℝ)*qa c ≤ trimV m K c d u := by
    unfold trimV
    have := sub_pos.mpr hb
    exact le_add_of_nonneg_left (by positivity)
  have hv : sqrt (qa c) ≤ v := by
    apply le_min (sqrt_le_sqrt (by linarith only [hc,hb]))
    apply sqrt_le_sqrt
    rw [le_div_iff₀ hm',mul_comm]
    exact hV
  have hvb : v ≤ bStar c := min_le_left _ _
  rcases hvb.eq_or_lt with he|hlt
  · left
    rw [he] at hit
    have e : refund c D 0 = 13*cubic c D/(bStar c)^2 := by simp [refund,localV,payBack]
    simp only [Tip.accepts,Tip.z,cap,e,totalScore,zero_mul,mul_zero,add_zero,neg_zero,
      le_refl,and_true]
    unfold Y at hit
    linarith only [hit]
  right
  have he : v = sqrt (trimV m K c d u/m) := min_eq_right
    (le_of_not_ge (fun hg => hlt.ne (min_eq_left hg)))
  have he' : v^2*(m:ℝ) = trimV m K c d u := by
    have hg := (mul_nonneg hm'.le ha.le).trans hV
    rw [he,sq_sqrt (div_nonneg hg hm'.le),div_mul_cancel₀ _ hm'.ne']
  have score (t : ℝ) : totalScore c d t f =
      radius m K + t*(x*((bStar c)^2-v^2)) := by
    change radius m K + t*d*(3*c*m-trimV m K c d u) = _
    rw [← he', bSq hc]
    unfold d
    field_simp
  rcases le_total (bStar c-v) (spanB c D*d) with hnear|hfar
  · left
    unfold Tip.accepts
    rw [score]
    have h := nearRemainderGeneral hc ha hk hJ hx' hd hd1 hY hsmall hv hvb hnear hit
    exact ⟨by change 2*bStar c*x + -refund c D 0*Y -
                 (J+B*((spanB c D)^2/bStar c + liftB c D*spanB c D)) ≤
               radius m K + 1/bStar c*(x*((bStar c)^2-v^2))
              nlinarith only [h.1],h.2⟩
  · right
    unfold Tip.accepts
    rw [score]
    exact ⟨farRemainder hc ha hk hx' hd hY hv hvb hfar hit,by simp [far]⟩

#print axioms acceptsGeneral
end ArcCost.Endpoint.MD.Refined
end

