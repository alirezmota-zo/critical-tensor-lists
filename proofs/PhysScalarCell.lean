import PhysScalarPoly
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.PhysScalar
set_option maxHeartbeats 1800000

lemma lin_bnd {v H x : ℝ} (hv : 0 ≤ v) (hx : |x| ≤ H) : |v*x| ≤ v*H := by
  rw [abs_mul, abs_of_nonneg hv]
  exact mul_le_mul_of_nonneg_left hx hv

lemma sq_bnd {v H x : ℝ} (hH : 1 ≤ H) (hx : |x| ≤ H) : |v^2*x| ≤ (v*H)^2 := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg v), mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

lemma phi_close {c D S U H v : ℝ} (b : Box c D S U H) (hv : 0 ≤ v)
    (hH : 1 ≤ H) (ht : v*H ≤ 1/1000000) :
    |phi c D v S - S| ≤ 1 := by
  have h1 := abs_le.mp (lin_bnd hv b.P0)
  have h2 := abs_le.mp (sq_bnd (v:=v) hH b.Q0)
  have t0 : 0 ≤ v*H := mul_nonneg hv (by linarith)
  unfold phi
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma G_anti {c D S U H v : ℝ} (b : Box c D S U H) (hv : 0 ≤ v)
    (hH : 1 ≤ H) (ht : v*H ≤ 1/1000000) (hs : S ≤ U) :
    G c D v U ≤ G c D v S := by
  have h1 := abs_le.mp (lin_bnd hv b.dP0)
  have h2 := abs_le.mp (sq_bnd (v:=v) hH b.dQ0)
  have t0 : 0 ≤ v*H := mul_nonneg hv (by linarith)
  have l : 0 ≤ 1+v*dP c U S-v^2*dQ c D U S := by nlinarith
  have id : phi c D v U - phi c D v S =
      (U-S)*(1+v*dP c U S-v^2*dQ c D U S) := by
    unfold phi
    linear_combination v*P_diff c U S - v^2*Q_diff c D U S
  exact Real.exp_le_exp.mpr (neg_le_neg (sub_nonneg.mp
    (id.symm ▸ mul_nonneg (sub_nonneg.mpr hs) l)))

lemma exp_gap (x y : ℝ) :
    4*(exp (-x)-exp (-y)) ≤ exp (-2*x+y-(exp (-(y-x-u))-1)^2) := by
  have he : exp (-(y-x-u)) = exp (-(y-x))*2 := by
    rw [show -(y-x-u) = -(y-x)+u by ring, exp_add, u, exp_log (by norm_num : (0:ℝ)<2)]
  have ha : exp (-2*x+y) * exp (-(y-x)) = exp (-x) := by
    rw [← exp_add]; congr 1; ring
  have hb : exp (-x) * exp (-(y-x)) = exp (-y) := by
    rw [← exp_add]; congr 1; ring
  rw [sub_eq_add_neg (-2*x+y), exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le)
  rw [he]
  linear_combination (4*exp (-(y-x))-4)*ha + 4*hb

def w (c v S U : ℝ) := U-S-u-v*(k c S-p c S)
def remB (c D v S U : ℝ) :=
  v*c*(U-S-u)^2-v^2*(Q c D U-Q c D (S+u))

lemma phi_identity (c D v S U : ℝ) :
    -2*phi c D v S + phi c D v U = U-2*S-v*c*S^2-v^2*D*S^3 +
      (2*(v*k c S)*w c v S U + (v*k c S)^2 + remB c D v S U) := by
  unfold phi w remB
  linear_combination -v*P_eq c S + v*P_shift c S U + v^2*Q_eq c D S

lemma far_identity (c D v S U : ℝ) :
    2*(v*k c S)*w c v S U + (v*k c S)^2 + remB c D v S U =
    v*(P c U-P c (S+u)) + v^2*(-(k c S)^2+2*k c S*p c S-(Q c D U-Q c D (S+u))) := by
  unfold w remB
  linear_combination -v*P_shift c S U

lemma shift_identity (c D v S U : ℝ) :
    phi c D v U-phi c D v S-u-(w c v S U+v*k c S) =
      v*(P c U-P c (S+u))-v^2*(Q c D U-Q c D S) := by
  unfold phi w
  linear_combination v*p_eq c S

lemma box_gap {c D S U H v : ℝ} (b : Box c D S U H) (hv : 0 ≤ v)
    (hH : 1 ≤ H) (ht : v*H ≤ 1/1000000) :
    2*(v*k c S)*w c v S U + (v*k c S)^2 + remB c D v S U -
      (exp (-(phi c D v U-phi c D v S-u))-1)^2 ≤
    500*(v*H)^3 - gam * min 1 ((w c v S U)^2) := by
  have t0 : 0 ≤ v*H := mul_nonneg hv (by linarith)
  have t2 : (v*H)^2 ≤ v*H := by nlinarith
  have hA := lin_bnd hv b.k0
  have hp := lin_bnd hv b.p0
  have hP := lin_bnd hv b.pShift
  have hQ := sq_bnd (v:=v) hH b.qDiff
  have hw : |U-S-u| ≤ |w c v S U| + 2*(v*H) := by
    rw [show U-S-u = w c v S U + (v*k c S - v*p c S) by unfold w; ring]
    exact (abs_add_le ..).trans (add_le_add le_rfl
      ((abs_sub ..).trans (by linarith only [hA,hp])))
  have hh : 0 ≤ |w c v S U| + 2*(v*H) := by positivity
  apply displaced t0 ht hA
  · rw [show phi c D v U - phi c D v S - u - w c v S U =
        v*(P c U-P c (S+u)) - v^2*(Q c D U-Q c D S) + v*k c S by
          linear_combination shift_identity c D v S U]
    refine (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add hP hQ)) hA
      |>.trans ?_)
    linarith only [t2]
  · rw [shift_identity, P_diff]
    have h0 := mul_le_mul (lin_bnd hv b.dPs) hw (abs_nonneg _) t0
    rw [← abs_mul, show v*dP c U (S+u)*(U-S-u) = v*((U-(S+u))*dP c U (S+u)) by ring] at h0
    exact (abs_sub ..).trans ((add_le_add h0 hQ).trans (le_of_eq (by ring)))
  · unfold remB
    rw [Q_diff]
    have h0 := mul_le_mul (lin_bnd hv b.c0) (pow_le_pow_left₀ (abs_nonneg _) hw 2)
      (sq_nonneg _) t0
    rw [sq_abs] at h0
    have h1 := mul_le_mul (sq_bnd (v:=v) hH b.dQs) hw (abs_nonneg _) (sq_nonneg _)
    rw [← abs_mul, show v^2*dQ c D U (S+u)*(U-S-u) =
        v^2*((U-(S+u))*dQ c D U (S+u)) by ring] at h1
    exact sub_le_iff_le_add.mpr (by
      have h2 := mul_le_mul_of_nonneg_right (le_abs_self (v*c)) (sq_nonneg (U-S-u))
      have h3 := neg_le_abs (v^2*((U-(S+u))*dQ c D U (S+u)))
      linarith only [h0,h1,h2,h3])
  · rw [far_identity]
    have h0 := (le_abs_self _).trans hP
    have h1 := (le_abs_self _).trans (sq_bnd (v:=v) hH b.qFar)
    linarith only [h0,h1,t2]

end ArcCost.Endpoint.MD.PhysScalar
end

