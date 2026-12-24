import PhysNet
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
def varPay (α β : ℝ) := α^2 - 10*α*β+33*β^2
def charge (m K : ℕ) (α β x : ℝ) (k : Fin m → ℕ) :=
  (x/m)*(α*((K:ℝ)-m)+β*(3*m-Wide.Q k))-varPay α β*(x^2/m)
def terminal (m K : ℕ) (c R η z x : ℝ) :=
  rate6 c*x-log 2*radius m K-R*(x^2/m)+η*|radius m K-z|
def dominates (m : ℕ) (c D ε J x R η z α β α' β' : ℝ) : Prop :=
  ∀ (K : ℕ) (f), f ∈ keep m K c D ε J x →
    terminal m K c R η z x ≤ 0 ∨
    terminal m K c R η z x ≤ charge m K α β x (fun i => (f i).val) ∨
    terminal m K c R η z x ≤ charge m K α' β' x (fun i => (f i).val)
def sumLaw (α β α' β' η δ : ℝ) :=
  ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ (x : ℝ), 1 ≤ x → x ≤ t*m →
    ∀ (c D ε J R z : ℝ), dominates m c D ε J x R η z α β α' β' →
    (∑ K ∈ range (m+2), ((keep m K c D ε J x).card : ℝ)) ≤
       C / sqrt m * exp (m*log 4-rate6 c*x+(R+δ)*(x^2/m))
end ArcCost.Endpoint.MD
end
