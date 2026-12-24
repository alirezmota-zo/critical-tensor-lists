import GeneralCubicActualInverse
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 3000000
theorem inverseGeneralCubicAllLoss {B : ℝ} (hB : 1 ≤ B) (p : Physical)
    {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ L : ℕ → ℕ, 0 < L m → 1 ≤ loss6 L m → (loss6 L m)^3 ≤ B*(m:ℝ)^2 →
      |rate6 p.c6*(m*sqrt (p.E6 a b L m))-loss6 L m
        - (coeff p.c6 (physicalD p))/(rate6 p.c6)^2*(loss6 L m)^2/m
        + log (loss6 L m/rate6 p.c6)/2| ≤ C := by
  let r := rate6 p.c6
  let g := coeff p.c6 (physicalD p)
  have hr : 0 < r := rate6_pos p.c6_pos
  have hg : 0 < g := positive p hk
  obtain ⟨M,S,hM,hS,est⟩ := inverseGeneralCubic hB p H hk
  obtain ⟨C,hC,cnt⟩ := critUniformGeneral (B:=1) le_rfl p hk
  let S' := max 1 S
  let x := max 1 ((S'+C+2)/r)
  have hx : 1 ≤ x := le_max_left _ _
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hxx : S'+C+2 ≤ r*x := by
    have h := (div_le_iff₀ hr).mp (show (S'+C+2)/r ≤ x from le_max_right _ _)
    nlinarith only [h]
  have hev : ∀ᶠ m : ℕ in atTop, x^3 ≤ 1*(m:ℝ)^2 ∧ g*(x^2/m) ≤ 1 := by
    obtain ⟨N,hN⟩ := exists_nat_gt (max (x^3) (g*x^2)+1)
    filter_upwards [eventually_ge_atTop N] with m hm
    have hnm : (N:ℝ) ≤ m := by exact_mod_cast hm
    have hleft : x^3 ≤ (m:ℝ) := by
      have : x^3 ≤ max (x^3) (g*x^2) := le_max_left _ _
      linarith only [hN,hnm,this]
    have hx3 : 1 ≤ x^3 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hx 3
    have hm1 : 1 ≤ (m:ℝ) := hx3.trans hleft
    have hright : g*x^2 ≤ (m:ℝ) := by
      have : g*x^2 ≤ max (x^3) (g*x^2) := le_max_right _ _
      linarith only [hN,hnm,this]
    constructor
    · nlinarith only [hleft,hm1,mul_nonneg (show 0 ≤ (m:ℝ) by linarith) (show 0 ≤ (m:ℝ)-1 by linarith)]
    · rw [← mul_div_assoc]
      exact (div_le_one (by linarith)).mpr hright
  let T := r*x+S'+(g/r^2)*(S')^2+(|log r|+log S')/2+1
  have hT : 0 < T := by
    have hs' : 0 < S' := zero_lt_one.trans_le (le_max_left _ _)
    have hl : 0 ≤ log S' := Real.log_nonneg (le_max_left _ _)
    unfold T
    positivity
  refine ⟨max M T,lt_of_lt_of_le hM (le_max_left _ _),?_⟩
  filter_upwards [eventually_gt_atTop 0,est,cnt,hev] with m hm estm hmcount hevm
  intro L hl hs hc
  by_cases hs0 : S ≤ loss6 L m
  · exact (estm L hl hs0 hc).trans (le_max_left _ _)
  have hs' : loss6 L m ≤ S' := (le_of_not_ge hs0).trans (le_max_right _ _)
  have inv : (m:ℝ)*sqrt (p.E6 a b L m) ≤ x := by
    have hb := (abs_le.mp (hmcount x hx hevm.1)).2
    unfold Wide.err at hb
    have hb' : center6 m-countLog p.Z p.h m ((x/m)^2) ≥ S' := by
      have hlog : 0 ≤ log x := Real.log_nonneg hx
      change countLog p.Z p.h m ((x/m)^2)-center6 m+1/2*log x+r*x-g*(x^2/m) ≤ C at hb
      linarith only [hb,hxx,hlog,hevm.2]
    rw [mul_comm]
    have hi := p.invert6 H hm hl hxp (show (0:ℝ)<1 from zero_lt_one)
    simp only [div_one,mul_one] at hi
    exact hi.mpr (hs'.trans hb')
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hq : (loss6 L m)^2/(m:ℝ) ≤ S'^2 := by
    have h1 := pow_le_pow_left₀ (show 0 ≤ loss6 L m by linarith) hs' 2
    apply (div_le_iff₀ (show 0 < (m:ℝ) by exact_mod_cast hm)).mpr
    nlinarith only [h1,hm1,mul_nonneg (sq_nonneg S') (show 0 ≤ (m:ℝ)-1 by linarith)]
  have hlog : |log (loss6 L m/r)| ≤ |log r|+log S' := by
    rw [Real.log_div (show loss6 L m ≠ 0 by linarith) hr.ne']
    refine (abs_sub ..).trans ?_
    have h := Real.strictMonoOn_log.monotoneOn (show loss6 L m∈Set.Ioi 0 from show 0 < loss6 L m by linarith)
      (show S'∈Set.Ioi 0 from show 0 < S' from zero_lt_one.trans_le (le_max_left _ _)) hs'
    rw [abs_of_nonneg (Real.log_nonneg hs)]
    linarith only [h]
  have h0 : 0 ≤ r*((m:ℝ)*sqrt (p.E6 a b L m)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left inv hr.le
  have h2 : 0 ≤ g/r^2*(loss6 L m)^2/m := by positivity
  have h3 := mul_le_mul_of_nonneg_left hq (show 0 ≤ g/r^2 by positivity)
  have h3' : g/r^2*(loss6 L m)^2/m ≤ (g/r^2)*S'^2 := by
    rw [mul_div_assoc]
    exact h3
  change |r*((m:ℝ)*sqrt (p.E6 a b L m))-loss6 L m-g/r^2*(loss6 L m)^2/m+log (loss6 L m/r)/2| ≤ max M T
  apply le_trans _ (le_max_right _ _)
  unfold T
  have h4 := abs_le.mp hlog
  apply abs_le.mpr
  constructor <;> linarith only [h0,h1,h2,h3',h4.1,h4.2,hs,hs']
#print axioms inverseGeneralCubicAllLoss
end ArcCost.Endpoint.MD
end
