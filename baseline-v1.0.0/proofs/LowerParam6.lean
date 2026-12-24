import LowerTrial6
import Dense6
/-! Optimizing the trial parameters before taking any limits. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1800000

def rate6 (c : ℝ) := 2*log 2*sqrt (3*c)

lemma rate6_pos {c : ℝ} (hc : 0 < c) : 0 < rate6 c := by
  have := log_pos (show (1:ℝ)<2 by norm_num)
  unfold rate6
  positivity

structure Curved6 (Z c : ℝ) (h : ℝ → ℝ) : Prop where
  length : 0 < Z
  curvature : 0 < c
  lower : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s
  upper : ∀ C > c, ∃ z : ℝ, 0 < z ∧ ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+C*s^2

variable {Z c ε : ℝ} {h : ℝ → ℝ}

lemma optimized6 (H : Curved6 Z c h) (he : 0 < ε) :
    ∃ a b lam γ t : ℝ, 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < t ∧ 0 ≤ lam+a ∧
      (b+a)+(lam+a)/b=rate6 c+ε ∧
      ∀ q : ℝ, b/t ≤ q → ∃ F, Trial6 Z h q γ a lam F := by
  have hc := H.curvature
  have hu := log_pos (show (1:ℝ)<2 by norm_num)
  let b := log 2*sqrt (3*c)
  have hb : 0 < b := by unfold b; positivity
  have b2 : b^2 = 3*c*(log 2)^2 := by
    unfold b
    rw [mul_pow,sq_sqrt (by positivity),mul_comm]
  let a := ε*b/(b+6*(log 2)^2+2)
  have ha : 0 < a := by unfold a; positivity
  have ae : a*(b+6*(log 2)^2+2)=ε*b := div_mul_cancel₀ _ (by positivity)
  let lam := 3*(c+2*a)*(log 2)^2+a
  have hl : 3*(c+2*a)*(log 2)^2 < lam := lt_add_of_pos_right _ ha
  obtain ⟨z,hz,U⟩ := H.upper (c+a) (by linarith)
  obtain ⟨γ,hg,trial⟩ := trials6 (by positivity : 0<c+a) (by linarith) hl ha H.length z hz U
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 trial
  let T := max 1 Q
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨a,b,lam,γ,b/T,ha,hb,hg,div_pos hb ht,by unfold lam; positivity,?_,?_⟩
  · rw [show rate6 c = 2*b by unfold rate6 b; ring]
    unfold lam
    field_simp
    linarith only [ae,b2]
  · intro q hq
    rw [div_div_cancel₀ hb.ne'] at hq
    exact ⟨_,hQ q (le_trans (le_max_right _ _) hq)⟩

lemma min6 {m : ℕ} (hm : 0 < m) (H : Curved6 Z c h) {δ : ℝ} (hd : 0 < δ) :
    (sizes Z h m δ).Nonempty := by
  classical
  obtain ⟨x,hx⟩ := (cap_zero.eventually_lt_const hd).exists
  let f := fun s : ℝ => 2*s
  obtain ⟨_,J,i,⟨C⟩,_⟩ := coverExists zero_lt_one
    (show ∀ s : ℝ, 0 ≤ s → (1+1)*s ≤ f s by intro s _; unfold f; linarith) Z hm x
  let ok (j : J) := ∀ k, C.lo j k ≤ Z
  let l (j : J) := if ok j then C.lo j else (0 : Vec m)
  let u (j : J) := if ok j then C.hi j else (0 : Vec m)
  refine ⟨_,J,i,⟨⟨l,u,?_,?_,?_⟩⟩,rfl⟩
  · intro j k
    by_cases hj : ok j
    · simpa only [l,u,hj,↓reduceIte] using C.valid j k
    · simp [l,u,hj]
  · intro j
    by_cases hj : ok j
    · simp only [l,u,hj,↓reduceIte]
      refine le_trans ?_ ((C.cost j).trans (mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg _)))
      apply sum_le_sum
      intro k _
      exact sub_le_sub le_rfl ((le_add_of_nonneg_right
        (mul_nonneg H.curvature.le (sq_nonneg _))).trans (H.lower _ (C.valid j k).1 (hj k)))
    · have h0 : 0 ≤ h 0 := by simpa using H.lower 0 le_rfl H.length.le
      simp only [l,u,hj,↓reduceIte,Pi.zero_apply]
      exact (sum_nonpos fun _ _ => sub_nonpos.mpr h0).trans (by positivity)
  · intro z hz
    obtain ⟨j,g⟩ := C.covers z hz
    have hj : ok j := fun k => (g k).1.trans (hz k).2
    exact ⟨j,by simpa only [l,u,hj,↓reduceIte] using g⟩

lemma gridCard6 {m : ℕ} (hm : 0 < m) :
    ∃ N : ℕ, 0 < N ∧ (N:ℝ)^2 ≤ m ∧ (1/2)*log m-log 2 ≤ log N := by
  have p : (1:ℝ) ≤ m := by exact_mod_cast hm
  let N := ⌊sqrt m⌋₊
  have hn : 0 < N := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr p)
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hk : (N:ℝ) ≤ sqrt m := Nat.floor_le (sqrt_nonneg _)
  have hK : sqrt m ≤ 2*N := by linarith [show sqrt m < N+1 from Nat.lt_floor_add_one _]
  refine ⟨N,hn, (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mpr hk |>.trans
    (Real.sq_sqrt (by positivity)).le,?_⟩
  have eq := log_le_log (by positivity : 0 < sqrt m) hK
  rw [log_sqrt (by positivity),log_mul (by norm_num) (by positivity)] at eq
  linarith
#print axioms optimized6
#print axioms min6
#print axioms gridCard6
end ArcCost.Endpoint
end
