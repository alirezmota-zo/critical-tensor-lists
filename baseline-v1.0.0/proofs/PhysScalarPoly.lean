import PhysScalarGap
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD.PhysScalar
set_option maxHeartbeats 1800000

def u : ℝ := log 2

def k (c S : ℝ) := c*(S+2*u)
def p (c S : ℝ) := c*(2*u*S+3*u^2)
def P (c S : ℝ) := c*(S^2+2*u*S+3*u^2)
def Q (c D S : ℝ) :=
  -D*(S^3+3*u*S^2+9*u^2*S+13*u^3) +
  c^2*((4*u-1)*(S^2+2*u*S+3*u^2)+(14*u^2-4*u)*(S+u)+(12*u^3-4*u^2))

def dP (c X Y : ℝ) := c*(X+Y+2*u)
def dQ (c D X Y : ℝ) :=
  -D*(X^2+X*Y+Y^2+3*u*(X+Y)+9*u^2) +
  c^2*((4*u-1)*(X+Y+2*u)+(14*u^2-4*u))

def phi (c D v S : ℝ) := S+v*P c S-v^2*Q c D S
def G (c D v S : ℝ) := exp (-phi c D v S)

lemma P_diff (c X Y : ℝ) : P c X - P c Y = (X-Y)*dP c X Y := by
  unfold P dP; ring

lemma Q_diff (c D X Y : ℝ) : Q c D X - Q c D Y = (X-Y)*dQ c D X Y := by
  unfold Q dQ; ring

lemma P_eq (c S : ℝ) : 2*P c S - P c (S+u) = c*S^2 := by
  unfold P; ring

lemma P_shift (c S U : ℝ) :
    P c U - P c (S+u) = 2*k c S*(U-S-u)+c*(U-S-u)^2 := by
  unfold P k; ring

lemma p_eq (c S : ℝ) : P c (S+u) - P c S = p c S := by
  unfold P p; ring

lemma Q_eq (c D S : ℝ) :
    2*Q c D S - Q c D (S+u) = -D*S^3-(k c S)^2+2*k c S*p c S := by
  unfold Q k p; ring

lemma Q_zero (c D : ℝ) : Q c D 0 = reward c D := by
  unfold Q u reward; ring

/-- A polynomial envelope uniform on squares, allowing arbitrary fixed constants. -/
def Bnd (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∀ R S U : ℝ, 1 ≤ R → 0 ≤ S → S ≤ R → 0 ≤ U → U ≤ R →
    |f S U| ≤ C*R^n

lemma bC (x : ℝ) : Bnd (fun _ _ => x) := by
  refine ⟨1+|x|, 0, by linarith [abs_nonneg x], ?_⟩
  intro R S U _ _ _ _ _
  simp

lemma bS : Bnd (fun S _ => S) := by
  refine ⟨1, 1, le_rfl, ?_⟩
  intro R S U _ hs hs' _ _
  simpa [abs_of_nonneg hs] using hs'

lemma bU : Bnd (fun _ U => U) := by
  refine ⟨1, 1, le_rfl, ?_⟩
  intro R S U _ _ _ hu hu'
  simpa [abs_of_nonneg hu] using hu'

variable {f g : ℝ → ℝ → ℝ}

lemma badd (hf : Bnd f) (hg : Bnd g) : Bnd (fun S U => f S U + g S U) := by
  obtain ⟨C,n,hC,h⟩ := hf
  obtain ⟨D,m,hD,i⟩ := hg
  refine ⟨C+D,n+m, by linarith, ?_⟩
  intro R S U hr hs ht hu hw
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add
    ((h R S U hr hs ht hu hw).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (Nat.le_add_right ..)) (by linarith)))
    ((i R S U hr hs ht hu hw).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (Nat.le_add_left ..)) (by linarith))))

lemma bneg (hf : Bnd f) : Bnd (fun S U => -f S U) := by
  simpa [Bnd] using hf
lemma bsub (hf : Bnd f) (hg : Bnd g) : Bnd (fun S U => f S U - g S U) := by
  simpa only [sub_eq_add_neg] using badd hf (bneg hg)
lemma babs (hf : Bnd f) : Bnd (fun S U => |f S U|) := by
  simpa [Bnd] using hf

lemma bmul (hf : Bnd f) (hg : Bnd g) : Bnd (fun S U => f S U * g S U) := by
  obtain ⟨C,n,hC,h⟩ := hf
  obtain ⟨D,m,hD,i⟩ := hg
  refine ⟨C*D,n+m, one_le_mul_of_one_le_of_one_le hC hD, ?_⟩
  intro R S U hr hs ht hu hw
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h R S U hr hs ht hu hw) (i R S U hr hs ht hu hw)
    (abs_nonneg _) ((abs_nonneg _).trans (h R S U hr hs ht hu hw))

lemma bpow (n : ℕ) (hf : Bnd f) : Bnd (fun S U => f S U ^ n) := by
  obtain ⟨C,m,hC,h⟩ := hf
  refine ⟨C^n,m*n, one_le_pow₀ hC, ?_⟩
  intro R S U hr hs ht hu hw
  rw [abs_pow, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h R S U hr hs ht hu hw) n

lemma bmax (hf : Bnd f) (hg : Bnd g) : Bnd (fun S U => max (f S U) (g S U)) := by
  obtain ⟨C,m,hC,h⟩ := badd (babs hf) (babs hg)
  refine ⟨C,m,hC,?_⟩
  intro R S U hr hs ht hu hw
  refine le_trans ?_ (h R S U hr hs ht hu hw)
  change |max (f S U) (g S U)| ≤ |(|f S U| + |g S U|)|
  rw [abs_of_nonneg (add_nonneg (abs_nonneg (f S U)) (abs_nonneg (g S U))), max_def]
  split <;> linarith [abs_nonneg (f S U), abs_nonneg (g S U)]

local macro "polyBnd" : tactic =>
  `(tactic| repeat first | exact bS | exact bU | apply bC | apply badd | apply bsub | apply bmul | apply bneg | apply bpow | apply bmax | apply babs | assumption)

lemma bP (c : ℝ) (hf : Bnd f) : Bnd (fun S U => P c (f S U)) := by
  unfold P; polyBnd

lemma bQ (c D : ℝ) (hf : Bnd f) : Bnd (fun S U => Q c D (f S U)) := by
  unfold Q; polyBnd

lemma bdP (c : ℝ) (hf : Bnd f) (hg : Bnd g) : Bnd (fun S U => dP c (f S U) (g S U)) := by
  unfold dP; polyBnd

lemma bdQ (c D : ℝ) (hf : Bnd f) (hg : Bnd g) : Bnd (fun S U => dQ c D (f S U) (g S U)) := by
  unfold dQ; polyBnd

def localMax (c D S U : ℝ) : ℝ :=
  max |c| (
  max |P c S| (
  max |Q c D S| (
  max |k c S| (
  max |p c S| (
  max |dP c U S| (
  max |dQ c D U S| (
  max |dP c U (S+u)| (
  max |dQ c D U (S+u)| (
  max |P c U - P c (S+u)| (
  max |Q c D U - Q c D S| (
  |-(k c S)^2 + 2*k c S*p c S - (Q c D U - Q c D (S+u))|)))))))))))

lemma localBound (c D : ℝ) : Bnd (fun S U => localMax c D S U) := by
  unfold localMax k p
  repeat first | apply bP | apply bQ | apply bdP | apply bdQ | exact bS | exact bU | apply bC | apply badd | apply bsub | apply bmul | apply bneg | apply bpow | apply bmax | apply babs

structure Box (c D S U H : ℝ) : Prop where
  c0 : |c| ≤ H
  P0 : |P c S| ≤ H
  Q0 : |Q c D S| ≤ H
  k0 : |k c S| ≤ H
  p0 : |p c S| ≤ H
  dP0 : |dP c U S| ≤ H
  dQ0 : |dQ c D U S| ≤ H
  dPs : |dP c U (S+u)| ≤ H
  dQs : |dQ c D U (S+u)| ≤ H
  pShift : |P c U - P c (S+u)| ≤ H
  qDiff : |Q c D U - Q c D S| ≤ H
  qFar : |-(k c S)^2 + 2*k c S*p c S - (Q c D U - Q c D (S+u))| ≤ H

lemma box_of_bound {c D S U H : ℝ} (h : |localMax c D S U| ≤ H) : Box c D S U H := by
  have l := (le_abs_self _).trans h
  simp only [localMax,max_le_iff] at l
  rcases l with ⟨ac0, aP0, aQ0, ak0, ap0, adP0, adQ0, adPs, adQs, apShift, aqDiff, aqFar⟩
  exact ⟨ac0, aP0, aQ0, ak0, ap0, adP0, adQ0, adPs, adQs, apShift, aqDiff, aqFar⟩

end ArcCost.Endpoint.MD.PhysScalar
end

