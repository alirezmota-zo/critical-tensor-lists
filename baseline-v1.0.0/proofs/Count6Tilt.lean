import EndpointUpper
/-! An exponentially tilted generating function for atypical compositions.
All estimates are finite geometric sums with an explicit second-moment
remainder. The same tilt works simultaneously at every alphabet size. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1600000

theorem secondPartial (n : ℕ) :
    ∑ j ∈ range n, (j:ℝ)^2 * (1/2:ℝ)^j =
    6 - (2*(n:ℝ)^2+4*n+6)*(1/2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,pow_succ (1/2:ℝ)]
    ring

theorem secondLimit :
    Tendsto (fun n : ℕ => ∑ j ∈ range n, (j:ℝ)^2 * (1/2:ℝ)^j)
      atTop (𝓝 6) := by
  have h (k : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one k
    (r := (1:ℝ)/2) (by norm_num) (by norm_num)
  have hl := (tendsto_const_nhds (x:=(6:ℝ))).sub
    ((((h 2).const_mul 2).add ((h 1).const_mul 4)).add ((h 0).const_mul 6))
  simp only [mul_zero,add_zero,sub_zero] at hl
  apply hl.congr'
  exact Eventually.of_forall fun n => by simp only [secondPartial]; ring

private lemma tiltLine {s H X : ℝ} (hs : 0 < s) (hx : 0 ≤ X) (hh : X ≤ H) :
    exp (-s*X) ≤ 1 - (s/(1+s*H))*X := by
  have hp : 0 < 1+s*X := by positivity
  have hle : 1+s*X ≤ 1+s*H := by gcongr
  calc
    exp (-s*X) = 1/exp (s*X) := by rw [neg_mul,exp_neg,one_div]
    _ ≤ 1/(1+s*X) :=
      div_le_div_of_nonneg_left zero_le_one hp (by linarith [add_one_le_exp (s*X)])
    _ = 1 - s*X/(1+s*X) := by field_simp; ring
    _ ≤ 1 - s*X/(1+s*H) := sub_le_sub_left
      (div_le_div_of_nonneg_left (by positivity) hp hle) _
    _ = _ := by ring

private lemma finiteTilt {s : ℝ} (hs : 0 < s) (N n : ℕ) :
    ∑ j ∈ range n, (1/2:ℝ)^j * exp (-s*min ((j:ℝ)^2) ((N:ℝ)^2)) ≤
    2 - s/(1+s*(N:ℝ)^2) * ∑ j ∈ range N, (j:ℝ)^2 * (1/2:ℝ)^j := by
  let M := max n N
  let X (j : ℕ) := min ((j:ℝ)^2) ((N:ℝ)^2)
  let t := s/(1+s*(N:ℝ)^2)
  have hx (j : ℕ) : 0 ≤ X j := le_min (sq_nonneg _) (sq_nonneg _)
  have hm : ∑ j ∈ range N, (j:ℝ)^2 * (1/2:ℝ)^j ≤
      ∑ j ∈ range M, X j * (1/2:ℝ)^j := by
    calc
      _ = ∑ j ∈ range N, X j * (1/2:ℝ)^j := by
        apply sum_congr rfl
        intro j hj
        have h : (j:ℝ) ≤ N := Nat.cast_le.mpr (mem_range.mp hj).le
        unfold X
        rw [min_eq_left (pow_le_pow_left₀ (Nat.cast_nonneg j) h 2)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right n N))
        (fun j _ _ => mul_nonneg (hx j) (by positivity))
  have hg : ∑ j ∈ range M, (1/2:ℝ)^j ≤ 2 := by
    linarith only [geom_sum_mul (1/2:ℝ) M, show 0 ≤ (1/2:ℝ)^M by positivity]
  calc
    _ ≤ ∑ j ∈ range M, (1/2:ℝ)^j * exp (-s*X j) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left n N))
        (fun _ _ _ => by positivity)
    _ ≤ ∑ j ∈ range M, ((1/2:ℝ)^j - t * (X j * (1/2:ℝ)^j)) := by
      refine sum_le_sum fun j _ => ?_
      calc
        _ ≤ (1/2:ℝ)^j * (1 - t * X j) := mul_le_mul_of_nonneg_left
          (tiltLine hs (hx j) (min_le_right _ _)) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [sum_sub_distrib,← mul_sum]
      exact sub_le_sub hg (mul_le_mul_of_nonneg_left hm (by positivity))

theorem smallTilt {A : ℝ} (ha : A < 3) :
    ∃ H b s : ℝ, 0 < H ∧ 0 < b ∧ 0 < s ∧ ∀ n : ℕ,
      ∑ j ∈ range n, (1/2:ℝ)^j * exp (-s*min ((j:ℝ)^2) H) ≤
        2*exp (-s*A-b) := by
  obtain ⟨N,hN,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (secondLimit.eventually_const_lt (show 2*A<6 by linarith))).exists
  let H := (N:ℝ)^2
  let S := ∑ j ∈ range N, (j:ℝ)^2 * (1/2:ℝ)^j
  change 2*A < S at he
  have hh : 0 < H := by unfold H; positivity
  have hc : ContinuousAt (fun s : ℝ => S/(2*(1+s*H))) 0 := by
    fun_prop (disch := norm_num)
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), A < S/(2*(1+s*H)) :=
    (hc.tendsto.eventually_const_lt (by norm_num; linarith)).filter_mono
      nhdsWithin_le_nhds
  have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hA⟩ := (hp.and hev).exists
  let b := s*(S/(2*(1+s*H))-A)
  have hb : 0 < b := mul_pos hs (sub_pos.mpr hA)
  refine ⟨H,b,s,hh,hb,hs,fun n => (finiteTilt hs N n).trans ?_⟩
  calc
    2 - s/(1+s*H)*S = 2*((-s*A-b)+1) := by
      unfold b
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num)

#print axioms secondPartial
#print axioms secondLimit
#print axioms smallTilt
end ArcCost.Endpoint
end
