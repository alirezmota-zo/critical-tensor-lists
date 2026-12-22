import WideUpper
import Retained
open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.Wide
set_option maxHeartbeats 1500000
variable {Z c D z : ℝ} {h : ℝ → ℝ}

def WideLaw (Z c : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ t R : ℝ, 0 < t ∧ 0 < R ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x ≤ t*m →
    |err Z h c m x| ≤ R*(1+x^2/m)

theorem combine (H : Curved6 Z c h) (hD : 0 < D) (hz : 0 < z)
    (upper : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3) : WideLaw Z c h := by
  have h0 : shifted h Z c 0 := fun s hs ht => by simpa using H.lower s hs ht
  obtain ⟨a,ha,F⟩ := shiftedUpper H.length H.curvature le_rfl h0
  obtain ⟨t,A,B,ht,hB,G⟩ := R6Audit.lowerRetained H hD hz upper
  let R := max (max A B) (max (constPart Z c) (log 2*(802*c-0)))
  have rA : A ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have rB : B ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have rC : constPart Z c ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have rD : log 2*(802*c-0) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨min a t,R,lt_min ha ht,hB.trans_le rB,?_⟩
  filter_upwards [eventually_ge_atTop 2] with m hm x hx hx'
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have xp := zero_lt_one.trans_le hx
  have hy : 0 ≤ x^2/m := by positivity
  have f := F m hm x hx (hx'.trans (mul_le_mul_of_nonneg_right (min_le_left a t) hp.le))
  have g := G m x hx (hx'.trans (mul_le_mul_of_nonneg_right (min_le_right a t) hp.le))
  rw [log_div hp.ne' xp.ne'] at g
  apply abs_le.mpr
  constructor
  · unfold err center6
    linarith only [g,rA,mul_le_mul_of_nonneg_right rB hy]
  · linarith only [f,rC,mul_le_mul_of_nonneg_right rD hy]

theorem window (hc : 0 < c) (hD : 0 < D) (hz : 0 < z) (hzZ : z ≤ Z)
    (lower : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s)
    (upper : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3) : WideLaw Z c h := by
  refine combine ⟨hz.trans_le hzZ,hc,lower,?_⟩ hD hz upper
  intro C hC
  refine ⟨min z ((C-c)/D),lt_min hz (div_pos (sub_pos.mpr hC) hD),?_⟩
  intro s hs
  obtain ⟨l,u⟩ := le_min_iff.mp hs.2
  refine (upper s ⟨hs.1,l⟩).trans ?_
  linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hD).mp u) (sq_nonneg s)]

theorem squareWindow (counts : WideLaw Z c h) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^2 ≤ A*m →
      |err Z h c m x| ≤ B := by
  obtain ⟨t,R,ht,hR,F⟩ := counts
  refine ⟨R*(1+A),by positivity,?_⟩
  filter_upwards [F, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (A/t^2)),
    eventually_gt_atTop 0] with m hm hmt hn x hx hx'
  have hp : 0 < (m:ℝ) := by positivity
  have htm : A ≤ m*t^2 := (div_le_iff₀ (by positivity : 0 < t^2)).mp hmt
  have hx'' : x ≤ t*m := by
    nlinarith only [hx',mul_le_mul_of_nonneg_right htm hp.le,show 0 < t*m by positivity]
  exact (hm x hx hx'').trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ((div_le_iff₀ hp).mpr hx')) hR.le)

def witness (s : ℝ) := 2*s+s^2+49152*s^3

theorem witnessLaw : WideLaw 1 1 witness := by
  refine window (D:=49152) (z:=1) zero_lt_one (by norm_num) zero_lt_one le_rfl ?_ ?_
  · intro s hs _
    simpa [witness] using (show 2*s+s^2 ≤ 2*s+s^2+49152*s^3 from
      le_add_of_nonneg_right (by positivity))
  · intro s _
    simp [witness]

theorem witnessDrop : ∃ t : ℝ, 0 < t ∧ ∀ m : ℕ, 2 ≤ m → ∀ x : ℝ, 1 ≤ x → x ≤ t*m →
    err 1 witness 1 m x ≤ constPart 1 1 - 1246*log 2*(x^2/m) := by
  have sh : shifted witness 1 1 2048 := by
    intro s _ _
    unfold witness
    exact le_of_eq (by ring)
  obtain ⟨t,ht,g⟩ := shiftedUpper zero_lt_one zero_lt_one (by norm_num) sh
  refine ⟨t,ht,fun m hm x hx hx' => (g m hm x hx hx').trans ?_⟩
  exact le_of_eq (by ring)

theorem sharpness {x : ℕ → ℝ} (hx : ∀ᶠ m in atTop, 1 ≤ x m)
    (small : Tendsto (fun m => x m/m) atTop (𝓝 0))
    (large : Tendsto (fun m => (x m)^2/m) atTop atTop) :
    Tendsto (fun m => err 1 witness 1 m (x m)) atTop atBot := by
  obtain ⟨t,ht,h⟩ := witnessDrop
  apply tendsto_atBot.2
  intro A
  have hu : 0 < 1246*log 2 := by positivity
  filter_upwards [hx,small.eventually_lt_const ht,large.eventually
    (eventually_ge_atTop ((constPart 1 1 - A)/(1246*log 2))),eventually_ge_atTop 2] with m a b d hm
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine (h m hm (x m) a ((div_lt_iff₀ hp).mp b).le).trans ?_
  change (constPart 1 1 - A)/(1246*log 2) ≤ (x m)^2/m at d
  linarith only [(div_le_iff₀ hu).mp d]

#print axioms window
#print axioms squareWindow
#print axioms witnessLaw
#print axioms witnessDrop
#print axioms sharpness
end ArcCost.Endpoint.Wide
end
