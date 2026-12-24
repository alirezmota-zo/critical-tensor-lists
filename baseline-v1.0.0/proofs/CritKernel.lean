import CritMoment
import CritAnti
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
namespace Refined
set_option maxHeartbeats 1800000

structure Tip where
  t : ℝ
  τ : ℝ
  H : ℝ
  J : ℝ
  F : ℝ

namespace Tip
variable (p : Tip) {c D d x : ℝ} {m K : ℕ}
def alpha (c : ℝ) := p.τ - 2 * qa c * (log 2 * p.t)
def beta (c : ℝ) := (log 2 * p.t) * (c - qa c)
def U (c : ℝ) := costTilt (p.alpha c) (p.beta c)
def z (c x Y : ℝ) := 2*bStar c*x + p.H*Y - p.J
def valid (c D : ℝ) := 0 ≤ p.t ∧ p.alpha c ≤ 0 ∧ 0 ≤ p.beta c ∧
    p.U c + 2*bStar c*p.τ - log 2*p.H ≤ coeff c D
def accepts (c x : ℝ) (m K : ℕ) (f : Fin m → Fin (K+1)) :=
    p.z c x (x^2/m) ≤ totalScore c (x/m) p.t f ∧
    -p.F ≤ p.τ*(x/m)*(1-radius m K) + 2*bStar c*p.τ*(x^2/m)
def gain (c d : ℝ) (j : ℕ) :=
    -(j:ℝ) - p.t*d*((c-qa c)*sqTrim d j+2*qa c*j)
def biasTerm (c : ℝ) (m : ℕ) (x : ℝ) :=
    m+1+p.t*(x/m)*((3*c-qa c)*m) - p.z c x (x^2/m)
def normalizer (c D : ℝ) (m : ℕ) (x : ℝ) :=
    m*log 4-rate6 c*x+(coeff c D-p.U c)*(x^2/m)+log 2*(1+p.J)+p.F
def kernel (c D x : ℝ) (f : Fin m → Fin (m+2)) :=
    exp (p.normalizer c D m x) * ((∏ i, weight (p.alpha c) (p.beta c) (x/m) (f i).val) *
      exp (-|p.biasTerm c m x + ∑ i, p.gain c (x/m) (f i).val|/2))

lemma kernelNN (c D x : ℝ) (f : Fin m → Fin (m+2)) : 0 ≤ p.kernel c D x f := by
  unfold kernel weight
  positivity

lemma kernelOne (hv : p.valid c D) (hK : K < m+2) (f : Fin m → Fin (K+1))
    (ht : ∑ i, (f i).val = K) (ha : p.accepts c x m K f) :
    1 ≤ p.kernel c D x (fun i => Fin.castLE (show K+1 ≤ m+2 from hK) (f i)) := by
  let a := p.alpha c
  let b := p.beta c
  let d := x / m
  have htr : ∑ i, ((f i).val:ℝ) = K := by exact_mod_cast ht
  have hE : p.biasTerm c m x + ∑ i, p.gain c d (f i).val =
      totalScore c d p.t f - p.z c x (x^2/m) := by
    unfold gain biasTerm totalScore trimV trimQ radius d
    rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, htr]
    ring
  have hW : ∏ i, weight a b d (f i).val =
      exp (-(m+(K:ℝ))*log 2 + d*p.τ*(1-radius m K) +
        log 2*(totalScore c d p.t f-radius m K)) := by
    unfold weight
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum_add_distrib, ht, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, ← exp_sum, ← mul_sum, ← exp_log (by norm_num : (0:ℝ) < 1/2),
      ← exp_nat_mul, ← exp_add, log_div (by norm_num) (by norm_num), log_one]
    congr 1
    unfold trVal totalScore trimV trimQ radius a b alpha beta
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
      htr, sum_const, sum_const, card_univ, Fintype.card_fin]
    push_cast
    simp only [nsmul_eq_mul]
    ring
  change 1 ≤ exp _ * ((∏ i, weight a b d (f i).val) *
      exp (-|p.biasTerm c m x + ∑ i, p.gain c d (f i).val|/2))
  rw [hW, hE, abs_of_nonneg (sub_nonneg.mpr ha.1), ← exp_add, ← exp_add, one_le_exp_iff]
  have hs := mul_nonneg (show 0 ≤ log 2 - 1/2 by linarith only [log_two_gt_d9])
    (sub_nonneg.mpr ha.1)
  have hu := mul_le_mul_of_nonneg_right hv.2.2.2 (show 0 ≤ x^2/(m:ℝ) by positivity)
  have hF := ha.2
  have he : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, log_pow]; norm_num
  unfold normalizer rate6
  rw [he]
  change 0 ≤ _
  unfold z at hs ⊢
  unfold bStar d radius at *
  linarith only [hs,hu,hF]


lemma kernelBound (hv : p.valid c D) (ha : 0 < qa c) (hb : qa c < c) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (m : ℕ), 0 < m → ∀ x : ℝ, 0 ≤ x →
      x/m ≤ δ → m*(x/m)^3 ≤ 1 →
      ∑ f : Fin m → Fin (m+2), p.kernel c D x f ≤
        C / sqrt m * exp (m*log 4-rate6 c*x+coeff c D*(x^2/m)) := by
  obtain ⟨A,hA,anti⟩ := critAnti
  let a := p.alpha c
  let b := p.beta c
  obtain ⟨δ,hδ,ready⟩ := weightReady hv.2.1 hv.2.2.1
  let B := log 2*(1+p.J)+p.F+tune a b
  refine ⟨A*exp B,δ,by positivity,hδ,?_⟩
  intro m hm x hx hdx hd3
  let d := x / m
  let w (j : Fin (m+2)) := weight a b d j.val
  have hd : 0 ≤ d := by unfold d; positivity
  have hw (j : Fin (m+2)) : 0 ≤ w j := by unfold w weight; positivity
  obtain ⟨h0,h1,h2,h3⟩ := ready d hd hdx
  have hmass : ∑ j, w j ≤ exp (costTilt a b * d^2 + tune a b * d^3) := by
    unfold w
    rw [Fin.sum_univ_eq_sum_range (fun j => weight a b d j)]
    exact massBound hv.2.1 hv.2.2.1 hd h3 _
  have hgap : 1 ≤ p.gain c d 0 - p.gain c d 1 := by
    have ht := hv.1
    have hp := sub_pos.mpr hb
    norm_num [gain,sqTrim]
    linarith only [show 0 ≤ p.t*d*((c-qa c)*(1+d^2)⁻¹+2*qa c) by positivity]
  have hgap' : 1 ≤ (fun j : Fin (m+2) => p.gain c d j.val) 0 -
                  (fun j : Fin (m+2) => p.gain c d j.val) 1 := by
    simpa using hgap
  have h1' : 1/16 ≤ w 1 := by simpa [w,a,b] using h1
  have h := anti m m hm w (fun j => p.gain c d j.val) (p.biasTerm c m x)
    hw h0 h1' (hmass.trans h2) hgap'
  have htune : 0 ≤ tune a b := by
    have hmn : 0 ≤ 3*b-a := by
      have hna : a ≤ 0 := hv.2.1
      have hnb : 0 ≤ b := hv.2.2.1
      linarith
    have hnb : 0 ≤ b := hv.2.2.1
    have hu := costTilt_nonneg a b
    unfold tune
    positivity
  have hpow := pow_le_pow_left₀ (sum_nonneg (fun j _ => hw j)) hmass m
  unfold kernel
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left hpow (by positivity))) (exp_pos _).le)
  rw [← exp_nat_mul, show A*exp B/sqrt (m:ℝ) = A/sqrt m*exp B by ring,
    ← mul_assoc, mul_comm (exp _) (A / _), mul_assoc, mul_assoc, ← exp_add, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  have eq : m*d^2 = x^2/m := by unfold d; field_simp
  unfold B normalizer U
  change (m:ℝ)*d^3 ≤ 1 at hd3
  have he := mul_le_mul_of_nonneg_left hd3 htune
  have he' := congrArg (fun z => costTilt a b*z) eq
  unfold a b at he he' ⊢
  linarith only [he,he']

end Tip

lemma band {x : ℝ} {m : ℕ} (hm : 0 < m) (hx : 1 ≤ x) (h : x^5 ≤ (m:ℝ)^3) :
    x/m ≤ 1 ∧ m*(x/m)^3 ≤ 1 := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx0 := zero_lt_one.trans_le hx
  have hx1 : x ≤ m := by
    by_contra! h'
    have hp := pow_lt_pow_left₀ h' (by positivity) (by decide : 5 ≠ 0)
    linarith only [hp,h,pow_le_pow_right₀ hm1 (by decide : 3 ≤ 5)]
  refine ⟨(div_le_one (by positivity)).mpr hx1,?_⟩
  have hx3 : x^3 ≤ (m:ℝ)^2 := by
    by_contra! h'
    have hp := pow_lt_pow_left₀ h' (by positivity) (by decide : 5 ≠ 0)
    have ht := pow_le_pow_left₀ (by positivity) h 3
    linarith only [hp,ht,pow_le_pow_right₀ hm1 (by decide : 9 ≤ 10)]
  field_simp
  exact hx3

lemma thin {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ m : ℕ in atTop, ∀ x : ℝ,
    1 ≤ x → x^5 ≤ (m:ℝ)^3 → x/m ≤ δ := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/δ^3))] with m hm hd
  intro x hx h
  by_contra! h'
  have ht := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h' hδ.le (by decide : 3 ≠ 0))
    (show 0 < (m:ℝ) by positivity)
  linarith only [ht, (band hm hx h).2, (div_le_iff₀ (by positivity : 0 < δ^3)).mp hd]

end Refined
end ArcCost.Endpoint.MD
end
