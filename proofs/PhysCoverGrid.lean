import WideDefs
/-! A single nonlinear coordinate change before the divisor allocation.
The fourth power makes the map increasing globally. Only the right
endpoint needs a Lipschitz bound, and only on the preimage of the cube. -/
open Real Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000

variable {m K : ℕ} {Z c D a k L x t w : ℝ} {h : ℝ → ℝ}


def bend (a k L z : ℝ) := z - a*z^2 + k*z^3 + L*z^4

def bendLip (k L Z : ℝ) := 1 + 3*k*(2*Z)^2 + 4*L*(2*Z)^3

lemma bendLip_one (hk : 0 ≤ k) (hL : 0 ≤ L) (hz : 0 ≤ Z) :
    1 ≤ bendLip k L Z := by
  unfold bendLip
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

private lemma bend_aux (ha : 0 ≤ a) (hL : 8*a^3 ≤ L)
    (ht : 0 ≤ t) (hw : 0 ≤ w) :
    a*(t+w) ≤ 1/2+L*(t+w)*(t^2+w^2) := by
  have h0 : 0 ≤ L := le_trans (by positivity) hL
  rcases le_total (a*(t+w)) (1/2) with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have hs : 1 ≤ 8*a^2*(t^2+w^2) := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h 2,
      mul_nonneg (sq_nonneg a) (sq_nonneg (t-w))]
  linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg ha (add_nonneg ht hw)),
    mul_le_mul_of_nonneg_right hL (show 0 ≤ (t+w)*(t^2+w^2) by positivity)]

lemma bend_mono (ha : 0 ≤ a) (hk : 0 ≤ k) (hL : 8*a^3 ≤ L)
    (ht : 0 ≤ t) (htw : t ≤ w) :
    bend a k L t + (w-t)/2 ≤ bend a k L w := by
  unfold bend
  linarith only [mul_le_mul_of_nonneg_right (bend_aux ha hL ht (ht.trans htw))
    (sub_nonneg.mpr htw),mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htw 3) hk]

lemma bend_lower (ha : 0 ≤ a) (hk : 0 ≤ k) (hL : 8*a^3 ≤ L)
    (ht : 0 ≤ t) : t/2 ≤ bend a k L t := by
  simpa [bend] using bend_mono ha hk hL le_rfl ht

lemma bend_nonneg (ha : 0 ≤ a) (hk : 0 ≤ k) (hL : 8*a^3 ≤ L)
    (ht : 0 ≤ t) : 0 ≤ bend a k L t :=
  le_trans (by positivity) (bend_lower ha hk hL ht)

lemma bend_inverse (ha : 0 ≤ a) (hk : 0 ≤ k) (hL : 8*a^3 ≤ L)
    (ht : 0 ≤ t) (htZ : t ≤ Z) :
    ∃ y : ℝ, (0 ≤ y ∧ y ≤ 2*Z) ∧ bend a k L y = t := by
  have hz := ht.trans htZ
  have cont : Continuous (bend a k L) := by unfold bend; fun_prop
  exact intermediate_value_Icc (by positivity : 0 ≤ 2*Z) cont.continuousOn
    (show t ∈ Set.Icc (bend a k L 0) (bend a k L (2*Z)) from
      ⟨by simpa [bend] using ht,le_trans (by linarith only [htZ]) (bend_lower ha hk hL
        (show 0 ≤ 2*Z by positivity))⟩)

private lemma bend_lip (ha : 0 ≤ a) (hk : 0 ≤ k) (hL : 0 ≤ L)
    (ht : 0 ≤ t) (htw : t ≤ w) (hw : w ≤ 2*Z) :
    bend a k L w ≤ bend a k L t + bendLip k L Z * (w-t) := by
  have hw0 := ht.trans htw
  have ds := sub_nonneg.mpr htw
  have j : w^2+w*t+t^2 ≤ 3*(2*Z)^2 := by
    linarith only [pow_le_pow_left₀ hw0 hw 2, pow_le_pow_left₀ ht htw 2,
      mul_le_mul_of_nonneg_left htw hw0]
  have l : w^3+w^2*t+w*t^2+t^3 ≤ 4*(2*Z)^3 := by
    linarith only [pow_le_pow_left₀ hw0 hw 3,pow_le_pow_left₀ ht htw 3,
      mul_le_mul_of_nonneg_left htw (sq_nonneg w),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htw 2) hw0]
  unfold bend bendLip
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htw 2) ha,
    mul_le_mul_of_nonneg_right j (mul_nonneg hk ds),
    mul_le_mul_of_nonneg_right l (mul_nonneg hL ds)]

lemma bend_hit {y ρ : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hL : 8*a^3 ≤ L)
    (ht : 0 ≤ t) (hy : 0 ≤ y) (hyZ : y ≤ 2*Z) (hρ : 0 ≤ ρ) (hit : y ≤ t+ρ) :
    bend a k L y ≤ bend a k L t + bendLip k L Z * ρ := by
  have hz : 0 ≤ Z := by linarith only [hy,hyZ]
  have hp : 0 ≤ L := le_trans (by positivity) hL
  have hb := zero_le_one.trans (bendLip_one hk hp hz)
  rcases le_total t y with g|g
  · exact (bend_lip ha hk hp ht g hyZ).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (by linarith only [hit]) hb))
  linarith only [bend_mono ha hk hL hy g,g,mul_nonneg hb hρ]

private lemma bend_tangent (hk : 0 ≤ k) (hL : 0 ≤ L) (hc : 0 < c) (hd : 0 < D)
    (hs : 0 ≤ t) (hg : 0 ≤ bend a k L t) :
    c*t^2 + (D-2*a*c)*t^3 - 3*a*D*t^4 ≤ c*(bend a k L t)^2+D*(bend a k L t)^3 := by
  let g := bend a k L t
  have u : t-a*t^2 ≤ g := (le_add_of_nonneg_right
    (show 0 ≤ k*t^3 by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have sq : t^2-2*a*t^3 ≤ g^2 := by
    linarith only [mul_le_mul_of_nonneg_left u hs, sq_nonneg (g-t)]
  have cube : t^3-3*a*t^4 ≤ g^3 := by
    linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg t),
      mul_nonneg (sq_nonneg (g-t)) (add_nonneg hg (show 0 ≤ 2*t by positivity))]
  change _ ≤ c*g^2+D*g^3
  linarith only [mul_le_mul_of_nonneg_left sq hc.le,mul_le_mul_of_nonneg_left cube hd.le]

private lemma fourth_tail {j : ℝ} (ha : 0 ≤ a) (hd : 0 < D) (hL : 6*a*D ≤ L)
    (hj : 0 ≤ j) : L*((j+1)^4-2*j^4)+3*a*D*j^4 ≤ 17^4*L := by
  have hp : 0 ≤ L := le_trans (by positivity) hL
  have extra := mul_le_mul_of_nonneg_right hL (show 0 ≤ j^4 by positivity)
  rcases le_total j 16 with h|h
  · have h' := pow_le_pow_left₀ (show 0 ≤ j+1 by positivity)
      (show j+1 ≤ 17 by linarith) 4
    linarith only [mul_le_mul_of_nonneg_left h' hp,extra,
      show 0 ≤ L*j^4 by positivity]
  · have h' := pow_le_pow_left₀ (show 0 ≤ j+1 by positivity)
      (show j+1 ≤ (17/16)*j by linarith) 4
    linarith only [mul_le_mul_of_nonneg_left h' hp,extra,hp,
      show 0 ≤ L*j^4 by positivity]

lemma bend_distortion {j : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hL : 8*a^3 ≤ L)
    (hLD : 6*a*D ≤ L) (hc : 0 < c) (hd : 0 < D) (he : k = 2*a*c-D)
    (hh : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+D*s^3 ≤ h s)
    (hj : 0 ≤ j) (ht : 0 ≤ t) (inside : bend a k L (j*t) ≤ Z) :
    bend a k L ((j+1)*t) - h (bend a k L (j*t)) ≤
      (1-j)*t - ((c-a)*j^2+2*a*j+a)*t^2 + k*(3*j^2+3*j+1)*t^3 + 17^4*L*t^4 := by
  have hp : 0 ≤ L := le_trans (by positivity) hL
  have hg := bend_nonneg ha hk hL (mul_nonneg hj ht)
  have price := hh _ hg inside
  have g := bend_tangent hk hp hc hd (mul_nonneg hj ht) hg
  have q := mul_le_mul_of_nonneg_right (fourth_tail ha hd hLD hj) (show 0 ≤ t^4 by positivity)
  unfold bend at g price ⊢
  linarith only [price,g,q,congrArg (fun w : ℝ => w*j^3*t^3) he]

end ArcCost.Endpoint.MD
end
