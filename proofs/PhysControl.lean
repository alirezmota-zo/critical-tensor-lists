import PhysOptimal
import PhysCoverStep
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2500000
variable {m K : ℕ} {c D ε R x v r d Y J S : ℝ}
def center (c D ε x Y : ℝ) := 2*bStar c*x-refund c D ε*Y
def rare (c ε : ℝ) :=
  (2*bStar c*(log 2+ε)+1)/((bStar c)^2-(localV c ε)^2)
def αRare (c ε : ℝ) := -(2*qa c*rare c ε)
def βRare (c ε : ℝ) := (c-qa c)*rare c ε
def margin (c D ε R : ℝ) := R-(log 2*refund c D ε+extra c ε)
structure Fit (c D ε R : ℝ) : Prop extends GridParams c D ε where
  eu : ε < log 2
  lv : 0 < localV c ε
  bare : log 2*refund c D ε < R
  slack : log 2*refund c D ε+extra c ε < R

structure Small (c D ε R d Y : ℝ) : Prop where
  large : 1 ≤ Y
  pos : 0 < d
  side : (ceilPay c D ε+ε)*d ≤ sqrt (qa c)
  slope : |drift c ε| *d ≤ ε
  localLoss : |drift c ε| *d*(1+refund c D ε) ≤ margin c D ε R
  rareLoss : varPay (αRare c ε) (βRare c ε)*d ≤ 1

namespace Fit
variable (p : Fit c D ε R)
include p
lemma ltBase : localV c ε < bStar c := sub_lt_self _ p.he
lemma refundPos : 0 < refund c D ε := add_pos_of_nonneg_of_pos
  (p.toGridParams.pay_nonneg _) p.he
lemma scPos : 0 < scale c ε := div_pos (add_pos (by positivity)
  (mul_pos (by norm_num) p.he)) p.lv
lemma rarePos : 0 < rare c ε := by
  have h := sub_pos.mpr (pow_lt_pow_left₀ p.ltBase p.lv.le (by decide : 2 ≠ (0:ℕ)))
  have := bp p.hc
  have := p.he
  unfold rare
  positivity

lemma distant (q : Small c D ε R d Y) (hx : 0 < x) (hy : Y = d*x)
    (hr : 0 ≤ r) (hv : 0 ≤ v) (hvl : v < localV c ε)
    (eq : S = x*((bStar c)^2-v^2)) (hgap : r < center c D ε x Y) :
    rate6 c*x - log 2*r - R*Y + ε*|r-center c D ε x Y| ≤
      rare c ε*S-varPay (αRare c ε) (βRare c ε)*Y := by
  have sq : v^2 ≤ (localV c ε)^2 := pow_le_pow_left₀ hv hvl.le _
  have hs : x*((bStar c)^2-(localV c ε)^2) ≤ S := by
    rw [eq]; exact mul_le_mul_of_nonneg_left (sub_le_sub_left sq _) hx.le
  have h := mul_le_mul_of_nonneg_left hs p.rarePos.le
  have hid : rare c ε * (x*((bStar c)^2-(localV c ε)^2)) =
      x*(2*bStar c*(log 2+ε)+1) := by
    have pos := sub_pos.mpr (pow_lt_pow_left₀ p.ltBase p.lv.le (by decide : 2 ≠ (0:ℕ)))
    unfold rare
    field_simp
  rw [hid] at h
  have rp := (mul_pos (show 0 < log 2 by positivity) p.refundPos).trans p.bare
  have yp := zero_lt_one.trans_le q.large
  have val : varPay (αRare c ε) (βRare c ε)*Y ≤ x := by
    rw [hy,←mul_assoc]
    exact mul_le_of_le_one_left hx.le q.rareLoss
  rw [abs_of_neg (sub_neg.mpr hgap),show rate6 c = 2*log 2*bStar c by rfl]
  unfold center
  linarith only [h,val,mul_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) hr,
    mul_nonneg p.he.le hr,mul_pos rp yp,mul_pos (mul_pos p.he p.refundPos) yp]

lemma near (q : Small c D ε R d Y) (hx : 0 < x) (hy : Y = d*x)
    (hvl : localV c ε ≤ v) (hv : v ≤ bStar c)
    (hstop : 2*x*v-refund c D ε*Y ≤ r)
    (eq : v < bStar c → S = x*((bStar c)^2-v^2)) (hgap : r < center c D ε x Y) :
    rate6 c*x - log 2*r - R*Y + ε*|r-center c D ε x Y| ≤
      drift c ε*d*(1-r)+scale c ε*S-varPay (-(tilt c ε)) (tilt c ε)*Y := by
  let g := center c D ε x Y-r
  have gp : 0 < g := sub_pos.mpr hgap
  have gmax : g ≤ 2*x*(bStar c-v) := by unfold g center; linarith only [hstop]
  have vb : v < bStar c := by
    by_contra! bad
    rw [le_antisymm hv bad] at gmax
    linarith
  have id : scale c ε * localV c ε = log 2+2*ε := div_mul_cancel₀ _ p.lv.ne'
  have gain : (log 2+2*ε)*g ≤ scale c ε*S := by
    rw [eq vb,← id]
    calc
      _ ≤ scale c ε * localV c ε * (2*x*(bStar c-v)) :=
        mul_le_mul_of_nonneg_left gmax (mul_pos p.scPos p.lv).le
      _ ≤ _ := by
        have h : 2*localV c ε ≤ bStar c+v := by linarith
        linarith only [mul_le_mul_of_nonneg_left h
          (mul_nonneg (mul_pos p.scPos hx).le (sub_pos.mpr vb).le)]
  have ge : -(|drift c ε| *d) ≤ drift c ε*d := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_abs_le _) q.pos.le
  have yp := zero_lt_one.trans_le q.large
  have hh : -(margin c D ε R*Y) ≤ drift c ε*d*(1+refund c D ε*Y) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ge
      (add_nonneg zero_le_one (mul_pos p.refundPos yp).le))
    linarith only [mul_le_mul_of_nonneg_right q.localLoss yp.le,
      mul_le_mul_of_nonneg_left q.large (mul_nonneg (abs_nonneg (drift c ε)) q.pos.le)]
  have hg : -(ε*g) ≤ drift c ε*d*g := by
    rw [←neg_mul]
    exact mul_le_mul_of_nonneg_right ((neg_le_neg q.slope).trans ge) gp.le
  rw [abs_of_neg (sub_neg.mpr hgap),show rate6 c = 2*log 2*bStar c by rfl]
  have eqY : 2*bStar c*drift c ε*Y = drift c ε*d*(2*bStar c*x) := by rw [hy]; ring
  unfold margin extra at hh
  unfold g center at gain hg
  unfold center
  linarith only [gain,hg,hh,eqY]

lemma common (hy : 0 ≤ Y) (hr : center c D ε x Y ≤ r) :
    rate6 c*x - log 2*r - R*Y + ε*|r-center c D ε x Y| ≤ 0 := by
  rw [abs_of_nonneg (sub_nonneg.mpr hr),show rate6 c = 2*log 2*bStar c by rfl]
  have l := mul_nonneg (sub_nonneg.mpr p.eu.le) (sub_nonneg.mpr hr)
  unfold center at l ⊢
  linarith only [l,mul_le_mul_of_nonneg_right p.bare.le hy]

end Fit
end ArcCost.Endpoint.MD
end
