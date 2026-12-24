import PhysDefs
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD

def speed (m K : ℕ) (c : ℝ) (k : Fin m → ℕ) :=
  min (sqrt (3*c)) (sqrt (atom m K c k/m))
def payBack (c D ε v : ℝ) := 13*cubic c D/v^2 + ε
def keep (m K : ℕ) (c D ε J x : ℝ) := (comps m K).filter fun f =>
  let v := speed m K c (fun i => (f i).val)
  2*x*v - payBack c D ε v*(x^2/m) - J*(1+x/sqrt m) ≤ radius m K
def UpperNet (Z c D : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t J : ℝ, 0 < t ∧ 0 < J ∧ ∀ᶠ m : ℕ in atTop,
    ∀ x : ℝ, 1 ≤ x → x ≤ t*m →
    ∃ (L : Type) (_ : Fintype L), Nonempty (Cover m L Z ((x/m)^2) h) ∧
      (Fintype.card L:ℝ) ≤ (∑ K ∈ range (m+2), ((keep m K c D ε J x).card : ℝ)) *
        (J * m / sqrt x)
end ArcCost.Endpoint.MD
end
