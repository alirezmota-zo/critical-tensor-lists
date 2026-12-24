import GeneralCubicKernel
import GeneralCubicAccept
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
namespace Refined
set_option maxHeartbeats 1800000

variable {c D J x : ℝ} {m K : ℕ}

lemma threeKernelsGeneral (Rbound : ℝ) (hc : 0 < c) (ha : 0 < qa c) (hb : qa c < c)
    (hp : 0 < coeff c D) (J : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^3 ≤ Rbound*(m:ℝ)^2 →
      (∀ K : ℕ, ∀ f ∈ tight m K c D J x, (cap c D J).accepts c x m K f ∨
        (nearGeneral c D J Rbound).accepts c x m K f ∨ (far c J).accepts c x m K f) →
      tightCount m c D J x ≤ C / sqrt m * exp (m*log 4-rate6 c*x+coeff c D*(x^2/m)) := by
  have v0 := capValid hc D J
  have v1 : (nearGeneral c D J Rbound).valid c D := nearValid hc hb D J
  have v2 := farValid hc ha hb hp J
  obtain ⟨A,a,hA,ha',ha0⟩ := Tip.kernelBoundGeneral _ Rbound v0 ha hb
  obtain ⟨B,b,hB,hb',hb0⟩ := Tip.kernelBoundGeneral _ Rbound v1 ha hb
  obtain ⟨C,d,hC,hd',hd0⟩ := Tip.kernelBoundGeneral _ Rbound v2 ha hb
  refine ⟨A+B+C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,thinGeneral (B:=Rbound) ha',thinGeneral (B:=Rbound) hb',thinGeneral (B:=Rbound) hd'] with m hm ua ub ud
  intro x hx hx5 hf
  have h0 := (zero_lt_one.trans_le hx).le
  have h3 := reserveGeneral hm hx5
  have ea := ha0 m hm x h0 (ua x hx hx5) h3
  have eb := hb0 m hm x h0 (ub x hx hx5) h3
  have ed := hd0 m hm x h0 (ud x hx hx5) h3
  apply le_trans (critPush c D J x (fun f =>
    (cap c D J).kernel c D x f + (nearGeneral c D J Rbound).kernel c D x f +
      (far c J).kernel c D x f)
    (fun f => add_nonneg (add_nonneg (Tip.kernelNN _ _ _ _ _) (Tip.kernelNN _ _ _ _ _))
      (Tip.kernelNN _ _ _ _ _)) ?_)
  · rw [sum_add_distrib, sum_add_distrib]
    exact (add_le_add (add_le_add ea eb) ed).trans (le_of_eq (by ring))
  · intro K hK f hff
    have ht : ∑ i, (f i).val = K := (mem_filter.mp (mem_filter.mp hff).1).2
    let g (i : Fin m) := Fin.castLE (show K+1 ≤ m+2 from hK) (f i)
    have nn0 := (cap c D J).kernelNN c D x g
    have nn1 := (nearGeneral c D J Rbound).kernelNN c D x g
    have nn2 := (far c J).kernelNN c D x g
    rcases hf K f hff with h | h | h
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (Tip.kernelOne _ v0 hK f ht h) nn1) nn2
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le nn0 (Tip.kernelOne _ v1 hK f ht h)) nn2
    · exact le_add_of_nonneg_of_le (add_nonneg nn0 nn1) (Tip.kernelOne _ v2 hK f ht h)

end Refined
end ArcCost.Endpoint.MD
end
