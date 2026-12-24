import CritTips
import CritPush
import CritCover
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
namespace Refined
set_option maxHeartbeats 1800000

variable {c D J x : ℝ} {m K : ℕ}

lemma capValid (hc : 0 < c) (D J : ℝ) : (cap c D J).valid c D := by
  have ho := optTotal hc D
  rw [optIdentity hc] at ho
  simp only [Tip.valid,cap,Tip.alpha,Tip.beta,Tip.U,costTilt]
  norm_num
  linarith only [ho,hc,show 0 < log 2*c by positivity]

lemma farValid (hc : 0 < c) (ha : 0 < qa c) (hb : qa c < c)
    (hp : 0 < coeff c D) (J : ℝ) : (far c J).valid c D := by
  have h := bp hc
  refine ⟨by simp only [far]; positivity, ?_, ?_, ?_⟩
  · simp only [Tip.alpha,far,zero_sub,neg_nonpos]
    positivity
  · have := sub_pos.mpr hb
    simp only [Tip.beta,far]
    positivity
  · let u := (Tip.mk (3/bStar c) 0 0 0 0).U c
    change u + 2*bStar c*0-log 2*(u/log 2) ≤ coeff c D
    rw [mul_div_cancel₀ _ (by positivity : log 2 ≠ 0)]
    linarith

lemma nearValid (hc : 0 < c) (hb : qa c < c) (D J : ℝ) : (near c D J).valid c D := by
  have hp := bp hc
  have h : log 2 * (1 / bStar c) = scale c 0 := by simp [scale,localV,div_eq_mul_inv]
  have ht : 0 ≤ tilt c 0 := by
    have := sub_pos.mpr hb
    unfold tilt
    rw [← h]
    positivity
  have he : (near c D J).alpha c = -tilt c 0 := by
    simp only [Tip.alpha,near,h,drift]
    ring
  have hf : (near c D J).beta c = tilt c 0 := by simp only [Tip.beta,near,h,tilt]
  refine ⟨by simp only [near]; positivity, he.le.trans (neg_nonpos.mpr ht), ht.trans hf.ge, ?_⟩
  rw [Tip.U,he,hf]
  have ho := optTotal hc D
  unfold extra varPay at ho
  simp only [near,costTilt]
  linarith only [ho]

lemma threeKernels (hc : 0 < c) (ha : 0 < qa c) (hb : qa c < c)
    (hp : 0 < coeff c D) (J : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^5 ≤ (m:ℝ)^3 →
      (∀ K : ℕ, ∀ f ∈ tight m K c D J x, (cap c D J).accepts c x m K f ∨
        (near c D J).accepts c x m K f ∨ (far c J).accepts c x m K f) →
      tightCount m c D J x ≤ C / sqrt m * exp (m*log 4-rate6 c*x+coeff c D*(x^2/m)) := by
  have v0 := capValid hc D J
  have v1 := nearValid hc hb D J
  have v2 := farValid hc ha hb hp J
  obtain ⟨A,a,hA,ha',ha0⟩ := Tip.kernelBound _ v0 ha hb
  obtain ⟨B,b,hB,hb',hb0⟩ := Tip.kernelBound _ v1 ha hb
  obtain ⟨C,d,hC,hd',hd0⟩ := Tip.kernelBound _ v2 ha hb
  refine ⟨A+B+C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,thin ha',thin hb',thin hd'] with m hm ua ub ud
  intro x hx hx5 hf
  have h0 := (zero_lt_one.trans_le hx).le
  have h3 := (band hm hx hx5).2
  have ea := ha0 m hm x h0 (ua x hx hx5) h3
  have eb := hb0 m hm x h0 (ub x hx hx5) h3
  have ed := hd0 m hm x h0 (ud x hx hx5) h3
  apply le_trans (critPush c D J x (fun f =>
    (cap c D J).kernel c D x f + (near c D J).kernel c D x f +
      (far c J).kernel c D x f)
    (fun f => add_nonneg (add_nonneg (Tip.kernelNN _ _ _ _ _) (Tip.kernelNN _ _ _ _ _))
      (Tip.kernelNN _ _ _ _ _)) ?_)
  · rw [sum_add_distrib, sum_add_distrib]
    exact (add_le_add (add_le_add ea eb) ed).trans (le_of_eq (by ring))
  · intro K hK f hff
    have ht : ∑ i, (f i).val = K := (mem_filter.mp (mem_filter.mp hff).1).2
    let g (i : Fin m) := Fin.castLE (show K+1 ≤ m+2 from hK) (f i)
    have nn0 := (cap c D J).kernelNN c D x g
    have nn1 := (near c D J).kernelNN c D x g
    have nn2 := (far c J).kernelNN c D x g
    rcases hf K f hff with h | h | h
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (Tip.kernelOne _ v0 hK f ht h) nn1) nn2
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le nn0 (Tip.kernelOne _ v1 hK f ht h)) nn2
    · exact le_add_of_nonneg_of_le (add_nonneg nn0 nn1) (Tip.kernelOne _ v2 hK f ht h)

end Refined
end ArcCost.Endpoint.MD
end
