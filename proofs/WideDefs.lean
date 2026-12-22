import Theorem6
open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.Wide
def Q {m : ℕ} (k : Fin m → ℕ) : ℝ := ∑ i, (k i : ℝ)^2
def speed {m : ℕ} (c : ℝ) (k : Fin m → ℕ) : ℝ :=
  min (sqrt (3*c)) (sqrt (c*Q k/m))
def gap (m K : ℕ) (c M x : ℝ) : ℝ :=
  2*x*sqrt (3*c)+M*(x^2/m)-((m:ℝ)+1-K)
def ceilingGap {m : ℕ} (c x : ℝ) (k : Fin m → ℕ) : ℝ :=
  1+2*sqrt c*(x/sqrt m)+2*sqrt (c/3)*(x/m)*max 0 (3*m-Q k)
def stopped (m K : ℕ) (c M x : ℝ) :=
  (comps m K).filter fun f => 0 ≤ gap m K c M x ∧
    gap m K c M x ≤ ceilingGap c x (fun i => (f i).val)
def shiftOK (m : ℕ) (c M x : ℝ) : Prop :=
  x ≤ m ∧ 2*x*sqrt (3*c)+M*(x^2/m) ≤ m/2 ∧ M*(x/m) ≤ sqrt (3*c)/4
def shifted (h : ℝ → ℝ) (Z c M : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+8*M*(3*c)*s^3 ≤ h s
def err (Z : ℝ) (h : ℝ → ℝ) (c : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  countLog Z h m ((x/m)^2) - center6 m + (1/2)*log x + rate6 c*x
end ArcCost.Endpoint.Wide
end
