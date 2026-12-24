import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Real
noncomputable section
namespace CriticalCubicWindow

def shiftPoly (u S : ℝ) : ℝ :=
  (1+S)^9 + 9*u*(1+S)^8 + 108*u^2*(1+S)^7 +
  1092*u^3*(1+S)^6 + 9450*u^4*(1+S)^5 +
  68166*u^5*(1+S)^4 + 393372*u^6*(1+S)^3 +
  1702548*u^7*(1+S)^2 + 4912515*u^8*(1+S) + 7087261*u^9

theorem shift_inverse (u S : ℝ) :
    2*shiftPoly u S - shiftPoly u (S+u) = (1+S)^9 := by
  unfold shiftPoly
  ring

theorem shift_nonnegative {u S : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ S) :
    0 ≤ shiftPoly u S := by unfold shiftPoly; positivity

theorem shift_monotone {u S U : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ S) (h : S ≤ U) :
    shiftPoly u S ≤ shiftPoly u U := by
  unfold shiftPoly
  gcongr

theorem absorb_profile {w v S B A C E R0 R1 shift : ℝ}
    (hv : 0 ≤ v) (hs : 0 ≤ S) (hA : 0 ≤ A)
    (hC : 2*(B+A) ≤ C) (hC0 : 0 ≤ C)
    (hgap : E-R0^2 ≤ -(3/4)*w^2 + B*(v^3*(1+S)^9))
    (hshift : shift ≤ -(7/8)*C*(v^3*(1+S)^9))
    (hpert : |R1^2-R0^2| ≤ (1/8)*C*(v^3*(1+S)^9)) :
    E+shift-R1^2+A*v^3*S^4 ≤ -(3/4)*w^2 := by
  have hnon : 0 ≤ v^3*(1+S)^9 := by positivity
  have hs4 : S^4 ≤ (1+S)^9 := by
    calc
      S^4 ≤ (1+S)^4 := by gcongr; linarith
      _ ≤ (1+S)^9 := by apply pow_le_pow_right₀ <;> linarith
  have hA' : A*v^3*S^4 ≤ A*(v^3*(1+S)^9) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hs4 (by positivity)
  have hpert' := (abs_le.mp hpert).1
  have hC' := mul_le_mul_of_nonneg_right hC hnon
  have hC'' := mul_nonneg hC0 hnon
  linarith only [hgap,hshift,hA',hpert',hC',hC'']

theorem cubic_reserve {m x K : ℝ} (hm : 0 < m) (h : x^3 ≤ K*m^2) :
    (x/m)*(x^2/m) ≤ K := by
  rw [div_mul_div_comm,← pow_succ',← sq]
  exact (div_le_iff₀ (sq_pos_of_pos hm)).2 h

theorem backup_cubic {m x K : ℝ} (hm : 1 ≤ m) (hx : 1 ≤ x)
    (hK : 1 ≤ K) (h : x^3 ≤ K*m^2) :
    (1+x^2/m)^2*sqrt x ≤ (2*K+2*K^2)*m := by
  have mp : 0 < m := by linarith
  have xp : 0 < x := by linarith
  have hp : 0 < K := by linarith
  have hxm : x ≤ K*m := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by positivity)
    calc
      x^3 ≤ K*m^2 := h
      _ ≤ K^3*m^3 := by
        have hK3 : K ≤ K^3 := by simpa using pow_le_pow_right₀ hK (show 1 ≤ 3 by decide : 1 ≤ 3)
        have hm3 : m^2 ≤ m^3 := by exact pow_le_pow_right₀ hm (by decide)
        exact mul_le_mul hK3 hm3 (by positivity) (by positivity)
      _ = (K*m)^3 := by ring
  have hs : sqrt x ≤ K*m := (sqrt_le_iff.mpr ⟨xp.le, by nlinarith only [hx]⟩).trans hxm
  have hsq : ((x^2/m)^2*sqrt x)^2 ≤ (K^2*m)^2 := by
    rw [mul_pow, sq_sqrt xp.le]
    have h3 := pow_le_pow_left₀ (show 0 ≤ x^3 by positivity) h 3
    have hK' : K^3 ≤ K^4 := by exact pow_le_pow_right₀ hK (by decide)
    have hh : x^9 ≤ K^4*m^6 := calc
      x^9 = (x^3)^3 := by ring
      _ ≤ (K*m^2)^3 := h3
      _ = K^3*m^6 := by ring
      _ ≤ K^4*m^6 := mul_le_mul_of_nonneg_right hK' (by positivity)
    field_simp
    nlinarith only [hh]
  have hb := le_of_sq_le_sq hsq (show 0 ≤ K^2*m by positivity)
  have hpoly : (1+x^2/m)^2 ≤ 2+2*(x^2/m)^2 := by nlinarith only [sq_nonneg (1-x^2/m)]
  have hmuls := mul_le_mul_of_nonneg_right hpoly (sqrt_nonneg x)
  linarith only [hmuls,hs,hb]

#print axioms shift_inverse
#print axioms shift_nonnegative
#print axioms shift_monotone
#print axioms absorb_profile
#print axioms cubic_reserve
#print axioms backup_cubic
end CriticalCubicWindow
end
