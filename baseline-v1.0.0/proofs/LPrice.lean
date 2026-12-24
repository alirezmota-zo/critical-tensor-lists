import LScalar
/-!
Uniform price variation over the retained grid. Write Y=x²/m. The range
x⁵≤m³ is exactly Y²≤m/x. Also Y²≤x by splitting at m=x². This makes
both the per-price slack loss and the grid variation bounded.
-/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.CritLow
set_option maxHeartbeats 2000000

variable {m x Y b v q g : ℝ}

lemma smallRatio (hm : 0 < m) (hx : 1 ≤ x) (hr : x^5 ≤ m^3) :
    (x^2/m)^2 ≤ m/x ∧ (x^2/m)^2 ≤ x := by
  have hp : 0 < x := by linarith
  have h : (x^2/m)^2 ≤ m/x := by
    field_simp
    linarith only [hr]
  refine ⟨h,?_⟩
  rcases le_total m (x^2) with h'|h'
  · exact h.trans ((div_le_iff₀ hp).mpr (by linarith only [h']))
  · have hy := (div_le_one hm).mpr h'
    exact (show (x^2/m)^2 ≤ 1 by
      nlinarith only [hy,show 0 ≤ x^2/m by positivity]).trans hx

lemma boundedErrors (hb : 0 < b) (hY : 0 < Y)
    (hl : b*Y^2 ≤ q) (hs : v^2*Y^2 ≤ 4) :
    v*Y ≤ 2 ∧ slack q * Y ≤ 1+1/b := by
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hl
  have h1 : (slack q * Y)^2 ≤ 1/b := by
    unfold slack
    rw [mul_pow,div_pow,sq_sqrt hq.le]
    field_simp
    linarith only [hl]
  rw [←mul_pow] at hs
  constructor
  · nlinarith only [hs,sq_nonneg (v*Y-2)]
  · nlinarith only [h1,sq_nonneg (slack q*Y-1/2)]

def loss (g b : ℝ) := (g*(2*b+1)*2+4*(1+1/b))/b^2

lemma payReserve (hg : 0 < g) (hb : 0 < b) (hv : 0 ≤ v) (hv' : v ≤ 1) (hY : 0 < Y)
    (hl : b*Y^2 ≤ q) (hs : v^2*Y^2 ≤ 4) :
    (g-loss g b/Y)*(b+v)^2 ≤ g*b^2 - 2*(2*slack q) := by
  obtain ⟨h1,h2⟩ := boundedErrors hb hY hl hs
  have hv2 : v^2 ≤ v := by nlinarith only [hv,hv']
  have here : g*((b+v)^2-b^2)*Y ≤ g*(2*b+1)*2 := by
    calc
      _ ≤ g*((2*b+1)*v)*Y := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hv2]) hg.le) hY.le
      _ = g*(2*b+1)*(v*Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have pay : g*(2*b+1)*2+4*(1+1/b) ≤ loss g b*(b+v)^2 := by
    calc
      _ = loss g b * b^2 := (div_mul_cancel₀ _ (by positivity : b^2 ≠ 0)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by gcongr; linarith only [hv])
        (by unfold loss; positivity)
  apply le_of_mul_le_mul_right _ hY
  rw [mul_right_comm (g-loss g b/Y),sub_mul,div_mul_cancel₀ _ hY.ne']
  linarith only [pay,here,h2]

lemma priceReserve {c D z : ℝ} (hm : 0 < m) (hx : 1 ≤ x) (hr : x^5 ≤ m^3)
    (hc : 0 < c) (hg : 0 < coeff c D) (hb : 0 < b) (heq : b = base c)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hsub : v^2*x ≤ 4) (hq : b*(m/x) ≤ q)
    (hz : z = coeff c D - loss (coeff c D) b / (x^2/m)) :
    z*(b+v)^2 ≤ reward c D - 2*(2*slack q) := by
  have hp : 0 < x := by linarith
  obtain ⟨h1,h2⟩ := smallRatio hm hx hr
  have hl := (mul_le_mul_of_nonneg_left h1 hb.le).trans hq
  have hs := (mul_le_mul_of_nonneg_left h2 (sq_nonneg v)).trans hsub
  rw [hz,←baseReward hc D,←heq]
  exact payReserve hg hb hv hv' (by positivity) hl hs

/-- The minimum price tends to infinity uniformly throughout the range. -/
lemma largePrice (hb : 0 < b) (T : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^5 ≤ (m:ℝ)^3 →
      x ≤ m ∧ T ≤ b*(m/x) := by
  let B := max 1 (T/b)
  have hB : 1 ≤ B := le_max_left _ _
  have hB' : 0 < B := by linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B^5))]
    with n hn x hx hr
  have xp : 0 < x := by linarith
  have mn : (1:ℝ) ≤ n := (one_le_pow₀ hB).trans hn
  have h1 : B^5 ≤ (n:ℝ)^2 := hn.trans (by nlinarith only [mn])
  have h2 : (B*x)^5 ≤ (n:ℝ)^5 := by
    rw [mul_pow]
    exact (mul_le_mul h1 hr (by positivity) (sq_nonneg _)).trans_eq (by ring)
  have h3 : B*x ≤ n := le_of_pow_le_pow_left₀ (by decide : 5 ≠ (0:ℕ)) (by positivity) h2
  have h4 : T/b ≤ n/x := (le_max_right _ _).trans ((le_div_iff₀ xp).mpr h3)
  exact ⟨(le_mul_of_one_le_left xp.le hB).trans h3,
    (div_le_iff₀ hb).mp h4 |>.trans_eq (mul_comm _ _)⟩

#print axioms priceReserve
#print axioms largePrice
end ArcCost.Endpoint.MD.CritLow
end
