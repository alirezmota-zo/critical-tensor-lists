import SharpLocal6
import SharpScalar6
import SharpUpper6
open Real Filter Finset Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 2400000
variable {Z c D z : ℝ} {h : ℝ → ℝ}

theorem sharpTrials6 (H : Curved6 Z c h) (hd : 0 < D) (hz : 0 < z)
    (hh : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3) :
    ∃ b γ β : ℝ, 0 < b ∧ 0 < γ ∧ 0 < β ∧ rate6 c=2*b ∧
      ∀ᶠ q : ℝ in atTop, ∃ F, Trial6 Z h q γ (β/q) (b^2+2*(b^2)^2/q) F := by
  have hc := H.curvature
  have hu := log_pos (show (1:ℝ)<2 by norm_num)
  let b := log 2*sqrt (3*c)
  have hb : 0 < b := by unfold b; positivity
  have b2 : b^2 = 3*c*(log 2)^2 := by
    unfold b
    rw [mul_pow,sq_sqrt (by positivity),mul_comm]
  obtain ⟨γ,β,hg,he,S⟩ := exactScalar6 hc hd hz hh
  refine ⟨b,γ,β,hb,hg,he,by unfold rate6 b; ring,?_⟩
  filter_upwards [S,eventually_ge_atTop (2*b^2),
    eventually_ge_atTop (1/(c*Z^2))] with q t hq hstop
  have p : 0 < q := (by positivity : 0 < 2*b^2).trans_le hq
  refine ⟨tail6 c q,p,tail6_anti hc p,(tail6_cont c q).continuousOn,
    tail6_stop hc p H.length ?_,?_,?_⟩
  · have := H.length
    linarith only [(div_le_iff₀ (by positivity : 0 < c*Z^2)).mp hstop]
  · have r : 3*c*(log 2)^2 ≤ q := by linarith [sq_nonneg b]
    rw [tail6_zero p r,← b2]
    exact sourceSharp6 (by positivity) hq
  · intro s u hs hu'
    rw [show β/q/q=β/q^2 by ring]
    exact t s u hs hu'

theorem exactLower6 (H : Curved6 Z c h) (hd : 0 < D) (hz : 0 < z)
    (hh : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3) :
    ∃ R : ℝ, ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^2 ≤ m →
      m*log 4 + (1/2)*log (m/x) - rate6 c*x - R ≤ countLog Z h m ((x/m)^2) := by
  obtain ⟨b,γ,β,hb,hg,he,bc,T⟩ := sharpTrials6 H hd hz hh
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 T
  obtain ⟨K,hK,F⟩ := dense6 zero_lt_one hb hg
  refine ⟨4/b+(2*(b^2)^2+β)/b^2+log K+log 2,?_⟩
  have lim : Tendsto (fun m : ℕ => b*sqrt m) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hb
  filter_upwards [lim.eventually (eventually_ge_atTop Q),eventually_gt_atTop 0] with m hq hm
  intro x hx hx'
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have xp : 0 < x := by linarith
  obtain ⟨N,n,hn,hn',hN,hs,g⟩ := localGrid6 hx hx'
  obtain ⟨L,i,⟨C⟩,eq⟩ := Nat.sInf_mem (min6 hm H (show 0 < (x/m)^2 by positivity))
  have cmp : sqrt m ≤ m/x := by
    rw [le_div_iff₀ xp]
    exact (mul_le_mul_of_nonneg_left ((Real.le_sqrt xp.le mp.le).mpr hx')
      (sqrt_nonneg _)).trans (Real.mul_self_sqrt mp.le).le
  have a := sharpPressure6 C H.length mp xp hx' hb he hn hn' hK g
    (F hN (div_pos mp xp)) (fun q h => hQ q (hq.trans
      ((mul_le_mul_of_nonneg_left cmp hb.le).trans h)))
  rw [countLog,eq,bc]
  linarith only [a,hs]

theorem sharpWindow6 (H : Curved6 Z c h) (hd : 0 < D) (hz : 0 < z)
    (hh : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3) :
    ∃ t R : ℝ, 0 < t ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^3 ≤ t*m →
      |countLog Z h m ((x/m)^2) - center6 m + (1/2)*log x + rate6 c*x| ≤ R := by
  obtain ⟨A,f⟩ := exactLower6 H hd hz hh
  obtain ⟨t,B,ht,g⟩ := exactUpper6 H.length H.curvature H.lower
  refine ⟨min t 1,max A B,lt_min ht zero_lt_one,?_⟩
  filter_upwards [f,g,eventually_gt_atTop 0] with m hm hm' mp
  intro x hx hx'
  have xp : 0 < x := by linarith
  have q := hx'.trans (mul_le_mul_of_nonneg_right (min_le_right t 1) (Nat.cast_nonneg _))
  have l := hm x hx (by nlinarith only [q,mul_le_mul_of_nonneg_left hx (sq_nonneg x)])
  have u := hm' x hx (hx'.trans
    (mul_le_mul_of_nonneg_right (min_le_left t 1) (Nat.cast_nonneg _)))
  rw [log_div (by positivity) xp.ne'] at l u
  unfold center6 rate6
  unfold rate6 at l
  exact abs_le.mpr ⟨by linarith only [l,le_max_left A B],by linarith only [u,le_max_right A B]⟩

theorem Physical.precise6 (p : Physical) (hk : p.κ = 2) :
    ∃ t R : ℝ, 0 < t ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^3 ≤ t*m →
      |countLog p.Z p.h m ((x/m)^2) - center6 m + (1/2)*log x + rate6 p.c6*x| ≤ R := by
  obtain ⟨_,_,hd,hz,hh⟩ := cubicArc6 p hk
  exact sharpWindow6 (p.curve6 hk) hd hz hh
#print axioms sharpWindow6
#print axioms Physical.precise6
end ArcCost.Endpoint
end
