import PhysMain
open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.MD

def sqTrim (d y : ℝ) := y^2/(1+(d*y)^2)
def trimQ {m : ℕ} (d : ℝ) (l : Fin m → ℕ) := ∑ i, sqTrim d (l i)
def trimV (m K : ℕ) (c d : ℝ) (l : Fin m → ℕ) :=
   (c-qa c)*trimQ d l + 2*qa c*K + m*qa c
def trimSpeed (m K : ℕ) (c d : ℝ) (l : Fin m → ℕ) :=
   min (sqrt (3*c)) (sqrt (trimV m K c d l / m))
def tight (m K : ℕ) (c D J x : ℝ) := (comps m K).filter fun f =>
   let v := trimSpeed m K c (x/m) (fun i => (f i).val)
   2*x*v - 13*cubic c D/v^2*(x^2/m) - J ≤ radius m K
def tightCount (m : ℕ) (c D J x : ℝ) :=
   ∑ K ∈ range (m+2), ((tight m K c D J x).card : ℝ)
def totalScore (c d t : ℝ) {m K : ℕ} (f : Fin m → Fin (K+1)) :=
   radius m K + t*d*(3*c*m-trimV m K c d (fun i => (f i).val))

end ArcCost.Endpoint.MD
end
