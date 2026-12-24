import CritKernel
import GeneralCubicBand
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.Refined
namespace Tip
variable (p : Tip) {c D d x : ℝ} {m K : ℕ}
lemma kernelBoundGeneral (Rbound : ℝ) (hv : p.valid c D) (ha : 0 < qa c) (hb : qa c < c) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (m : ℕ), 0 < m → ∀ x : ℝ, 0 ≤ x →
      x/m ≤ δ → m*(x/m)^3 ≤ Rbound →
      ∑ f : Fin m → Fin (m+2), p.kernel c D x f ≤
        C / sqrt m * exp (m*log 4-rate6 c*x+coeff c D*(x^2/m)) := by
  obtain ⟨A,hA,anti⟩ := critAnti
  let a := p.alpha c
  let b := p.beta c
  obtain ⟨δ,hδ,ready⟩ := weightReady hv.2.1 hv.2.2.1
  let B := log 2*(1+p.J)+p.F+tune a b*Rbound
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
  change (m:ℝ)*d^3 ≤ Rbound at hd3
  have he := mul_le_mul_of_nonneg_left hd3 htune
  have he' := congrArg (fun z => costTilt a b*z) eq
  unfold a b at he he' ⊢
  linarith only [he,he']

end Tip
end ArcCost.Endpoint.MD.Refined
end
