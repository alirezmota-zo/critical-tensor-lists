import WideMain
open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.MD

def coeff (c D : ℝ) := (c*(38*log 2-11)-13*log 2*D/c)/3
def reward (c D : ℝ) := (log 2)^2*((38*log 2-11)*c^2-13*log 2*D)
def mid (c s : ℝ) := max (log 2/2) (log 2+c*(1-2*log 2)*s)
def bias (c : ℝ) := c*(2*log 2-3*(log 2)^2)
def penalty (c q s t : ℝ) := min 1 ((q*(t-s)-mid c s-bias c/q)^2)
def sourceLog (c D ε q : ℝ) := -(3*(log 2)^2*c)/q+(reward c D-ε)/q^2
structure Trial (Z : ℝ) (h : ℝ → ℝ) (c D ε γ q : ℝ) (F : ℝ → ℝ) : Prop where
  price : 0 < q
  anti : AntitoneOn F (Set.Ici 0)
  cont : ContinuousOn F (Set.Icc 0 Z)
  zero : F Z = 0
  source : exp (sourceLog c D ε q) ≤ F 0
  cell : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    F s - F t ≤ (1/4)*exp (q*(t-h s)+ε/q^2 - γ*penalty c q s t)
def dev (Z : ℝ) (h : ℝ → ℝ) (c : ℝ) (m : ℕ) (x : ℝ) :=
  Wide.err Z h c m x / (x^2/m)
def qa (c : ℝ) := c*(1-1/(2*log 2))
def cubic (c D : ℝ) := 2*qa c*c-D
def adj (c D : ℝ) := 13*cubic c D/(3*c)
def atom (m K : ℕ) (c : ℝ) (k : Fin m → ℕ) :=
  (c-qa c)*Wide.Q k+2*qa c*K+m*qa c
def score (m K : ℕ) (c : ℝ) (k : Fin m → ℕ) := 3*c*m - atom m K c k
def radius (m K : ℕ) : ℝ := (m:ℝ)+1-K

end ArcCost.Endpoint.MD
end
