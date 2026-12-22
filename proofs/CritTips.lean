import CritKernel
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
namespace Refined
set_option maxHeartbeats 1800000

variable {c D J x : ℝ} {m K : ℕ}

def farH (c : ℝ) := (Tip.mk (3/bStar c) 0 0 0 0).U c / log 2
def boundB (c D : ℝ) := 13*cubic c D/qa c
def spanB (c D : ℝ) := farH c + boundB c D
def liftB (c D : ℝ) := 2 * boundB c D / bStar c
def cap (c D J : ℝ) : Tip := ⟨0,0,-refund c D 0,J,0⟩
def far (c J : ℝ) : Tip := ⟨3/bStar c,0,farH c,J,0⟩
def near (c D J : ℝ) : Tip :=
  ⟨1/bStar c,drift c 0,-refund c D 0,
    J+(spanB c D)^2/bStar c + liftB c D*spanB c D,
    -(drift c 0)*(1+J+2*spanB c D+boundB c D)⟩

end Refined
end ArcCost.Endpoint.MD
end
