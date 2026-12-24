import WideShell
import WideTilt
import WideCover
open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.Wide
set_option maxHeartbeats 1800000
variable {m : ℕ} {Z c M x : ℝ} {h : ℝ → ℝ}

def constPart (Z c : ℝ) :=
  log (128 * U6.meshBound6 Z (sqrt (c/2)) (sqrt (3*c))) + 4*log 2

theorem costLog (hm : 2 ≤ m) (hz : 0 < Z) (hc : 0 < c) (hx : 1 ≤ x)
    (ub : ∃ (L : Type) (_ : Fintype L), Nonempty (Cover m L Z ((x/m)^2) h) ∧
      (Fintype.card L:ℝ) ≤ 2*mass m c M x *
        (U6.meshBound6 Z (sqrt (c/2)) (sqrt (3*c))*m/sqrt x)) :
    err Z h c m x ≤ log (128 * U6.meshBound6 Z (sqrt (c/2)) (sqrt (3*c))) +
      allowance m c M x := by
  obtain ⟨L,i,C,H⟩ := ub
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have xp := zero_lt_one.trans_le hx
  let A := U6.meshBound6 Z (sqrt (c/2)) (sqrt (3*c))
  have ap : 0 < A := by unfold A U6.meshBound6; positivity
  have mem : Fintype.card L ∈ sizes Z h m ((x/m)^2) := ⟨L,i,C,rfl⟩
  have pos : 0 < (↑(sInf (sizes Z h m ((x/m)^2))) : ℝ) := by
    obtain ⟨J,j,⟨D⟩,he⟩ := Nat.sInf_mem (Set.nonempty_of_mem mem)
    obtain ⟨l,_⟩ := D.covers (fun _ => 0) (fun _ => ⟨le_rfl,hz.le⟩)
    have : Nonempty J := ⟨l⟩
    rw [he]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  have logged := log_le_log pos ((Nat.cast_le.mpr (Nat.sInf_le mem)).trans H)
  have T : 2*mass m c M x * (A*m/sqrt x) =
      128*A * (sqrt m/sqrt x) * exp (m*log 4-rate6 c*x+allowance m c M x) := by
    unfold mass
    field_simp
    nlinarith only [sq_sqrt hp.le]
  rw [T,log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul (by positivity)
     (by positivity),log_div (by positivity) (by positivity),log_sqrt hp.le,log_sqrt xp.le] at logged
  unfold err countLog center6
  dsimp only [A] at logged
  linarith only [logged]

lemma linearAllowance (hm : 2 ≤ m) (hc : 0 < c) :
    allowance m c M x ≤ 4*log 2+log 2*(802*c-M)*(x^2/m) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have u := log_pos (show (1:ℝ) < 2 by norm_num)
  have v : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have y : (sqrt c*(x/sqrt m))^2 = c*(x^2/m) := by
    rw [mul_pow,div_pow,sq_sqrt hc.le,sq_sqrt hp.le]
  have a := sq_nonneg (sqrt c*(x/sqrt m)-1)
  rw [sub_sq,y] at a
  have d := mul_le_mul_of_nonneg_left v (show 0 ≤ log 2*c*(x^2/m) by positivity)
  unfold allowance
  linarith only [d,mul_nonneg u.le a]

lemma smallShift (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ t : ℝ, 0 < t ∧ ∀ m : ℕ, 2 ≤ m → ∀ x : ℝ, 1 ≤ x → x ≤ t*m → shiftOK m c M x := by
  let b := sqrt (3*c)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨min 1 (min (1/(2*(2*b+M))) (b/(4*(M+1)))), by positivity, ?_⟩
  intro m hm x hx hu
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have xp := zero_lt_one.trans_le hx
  obtain ⟨a,g⟩ := le_min_iff.mp ((div_le_iff₀ hp).mpr hu)
  obtain ⟨e,f⟩ := le_min_iff.mp g
  have xm := (div_le_one hp).mp a
  refine ⟨xm,?_,?_⟩
  · have v := (le_div_iff₀ (by positivity : 0 < 2*(2*b+M))).mp e
    have w := mul_le_mul_of_nonneg_right v hp.le
    have q : x^2/m ≤ x := by
      rw [div_le_iff₀ hp, sq]
      exact mul_le_mul_of_nonneg_left xm xp.le
    rw [mul_right_comm,div_mul_cancel₀ x hp.ne'] at w
    unfold b at w
    linarith only [w,mul_le_mul_of_nonneg_left q hM]
  · have v := (le_div_iff₀ (by positivity : 0 < 4*(M+1))).mp f
    unfold b at v
    linarith only [v,div_pos xp hp]

theorem shiftedUpper (hz : 0 < Z) (hc : 0 < c) (hM : 0 ≤ M) (hh : shifted h Z c M) :
    ∃ t : ℝ, 0 < t ∧ ∀ m : ℕ, 2 ≤ m → ∀ x : ℝ, 1 ≤ x → x ≤ t*m →
      err Z h c m x ≤ constPart Z c + log 2*(802*c-M)*(x^2/m) := by
  obtain ⟨t,ht,F⟩ := smallShift hc hM
  refine ⟨t,ht,?_⟩
  intro m hm x hx hx'
  obtain ⟨L,i,C,E⟩ := stoppedCover hm hz hc hM hx (F m hm x hx hx') hh
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have xp := zero_lt_one.trans_le hx
  have tp : 0 < tiltParam m c x := by unfold tiltParam; positivity
  have sh := shells (M:=M) (x:=x) hm hc (fun K => pointTilt (K:=K) hm tp)
  have v := costLog (h:=h) (M:=M) hm hz hc hx
    ⟨L,i,C,E.trans (mul_le_mul_of_nonneg_right sh (by unfold U6.meshBound6; positivity))⟩
  unfold constPart
  linarith only [v,linearAllowance (M:=M) (x:=x) hm hc]

#print axioms shiftedUpper
end ArcCost.Endpoint.Wide
end
