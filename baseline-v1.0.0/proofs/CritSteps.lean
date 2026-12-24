import CritCommon
/-! A capped, Lipschitz score for stopping the divisor grid. -/
open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000

variable {m K : ℕ} {Z c D ε J x t w d : ℝ} {h : ℝ → ℝ}

lemma trimRise {y z : ℝ} (hd : 0 < d) (hy : 0 ≤ y) (hyz : y ≤ z) :
    sqTrim d z - sqTrim d y ≤ (z-y)/d := by
  have hz := hy.trans hyz
  have a : 0 < 1 + (d*y)^2 := by positivity
  have b : 0 < 1 + (d*z)^2 := by positivity
  unfold sqTrim
  field_simp
  have h : d*(z+y) ≤ (1+(d*z)^2)*(1+(d*y)^2) := by
    linarith only [sq_nonneg (d*z-1),sq_nonneg (d*y-1),sq_nonneg (d*z),
      sq_nonneg (d*y),sq_nonneg (d*z*(d*y))]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hyz)]

lemma trimStep {u l : Fin m → ℕ} (hd : 0 < d)
    (hu : ∑ i, u i = K) (hl : ∑ i, l i = K+1) (hul : ∀ i, u i ≤ l i) :
    trimQ d l - trimQ d u ≤ 1/d := by
  have diff : ∑ i, ((l i : ℝ)-u i) = 1 := by
    rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,hl,hu]
    push_cast
    ring
  unfold trimQ
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, ((l i : ℝ)-u i)/d := sum_le_sum fun i _ =>
      trimRise hd (Nat.cast_nonneg _) (by exact_mod_cast hul i)
    _ = _ := by rw [← sum_div,diff]

namespace GridParams
variable (p : GridParams c D ε)
include p

lemma speedTrimLo (hm : 0 < m) (_hd : 0 ≤ d) (K : ℕ) (u : Fin m → ℕ) :
    sqrt (qa c) ≤ trimSpeed m K c d u := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ht : 0 ≤ trimQ d u := sum_nonneg fun i _ => by unfold sqTrim; positivity
  have := p.ca
  have := p.ha
  apply le_min (sqrt_le_sqrt (by linarith only [p.hac,p.hc]))
  apply sqrt_le_sqrt
  rw [le_div_iff₀ hm',mul_comm]
  unfold trimV
  exact le_add_of_nonneg_left (by positivity)

lemma speedTrimHi (_hd : 0 ≤ d) (m K : ℕ) (u : Fin m → ℕ) :
    trimSpeed m K c d u ≤ speed m K c u := by
  have hq : trimQ d u ≤ Wide.Q u := sum_le_sum fun i _ =>
    div_le_self (sq_nonneg _) (le_add_of_nonneg_right (by positivity))
  exact min_le_min le_rfl (sqrt_le_sqrt (div_le_div_of_nonneg_right
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hq p.ca.le) le_rfl) le_rfl)
    (Nat.cast_nonneg _)))

lemma speedTrimSq (hm : 0 < m) (hd : 0 ≤ d) (K : ℕ) (u : Fin m → ℕ) :
    (trimSpeed m K c d u)^2 * m ≤ trimV m K c d u := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ht : 0 ≤ trimQ d u := sum_nonneg fun i _ => by unfold sqTrim; positivity
  have := p.ca
  have := p.ha
  have A : 0 ≤ trimV m K c d u := by unfold trimV; positivity
  have h := pow_le_pow_left₀ ((sqrt_nonneg _).trans (p.speedTrimLo hm hd K u))
    (show trimSpeed m K c d u ≤ sqrt (trimV m K c d u/m) from min_le_right _ _) 2
  rw [sq_sqrt (div_nonneg A hm'.le)] at h
  exact (le_div_iff₀ hm').mp h

lemma trimSquareStep {u l : Fin m → ℕ} (hm : room m c D ε x)
    (hu : ∑ i, u i = K) (hl : ∑ i, l i = K+1) (hul : ∀ i, u i ≤ l i) :
    (trimSpeed m (K+1) c (x/m) l)^2 - (trimSpeed m K c (x/m) u)^2 ≤ 10*c/x := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm.1
  have hx := zero_lt_one.trans_le hm.2.1
  have hc := p.hc
  have ha := p.ha
  have hd : 0 < x/m := by positivity
  have s₀ : 0 ≤ trimSpeed m (K+1) c (x/m) l := le_min (sqrt_nonneg _) (sqrt_nonneg _)
  have pos : 0 ≤ 10*c/x := by positivity
  rcases le_total (sqrt (3*c)) (sqrt (trimV m K c (x/m) u/m)) with g|g
  · rw [show trimSpeed m K c (x/m) u = sqrt (3*c) from min_eq_left g]
    exact le_trans (sub_nonpos.mpr (pow_le_pow_left₀ s₀ (min_le_left _ _) 2)) pos
  have ht : 0 ≤ trimQ (x/m) u := sum_nonneg fun i _ => by unfold sqTrim; positivity
  have ca := p.ca
  have A : 0 ≤ trimV m K c (x/m) u := by unfold trimV; positivity
  have eq : (trimSpeed m K c (x/m) u)^2*m = trimV m K c (x/m) u := by
    rw [trimSpeed,min_eq_right g,sq_sqrt (div_nonneg A hm'.le),div_mul_cancel₀ _ hm'.ne']
  have h1 : 1 ≤ 1/(x/m) := (one_le_div hd).mpr ((div_le_one hm').mpr hm.2.2.1)
  have add : trimV m (K+1) c (x/m) l - trimV m K c (x/m) u ≤ 10*c*(1/(x/m)) := by
    unfold trimV
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (trimStep hd hu hl hul) ca.le,
      mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h1 hc.le,
      p.hac, hc]
  apply le_of_mul_le_mul_right _ hm'
  have e : (10*c/x)*m = 10*c*(1/(x/m)) := by field_simp
  rw [e]
  linarith only [add,eq,p.speedTrimSq hm.1 hd.le (K+1) l]

end GridParams
end ArcCost.Endpoint.MD
end

