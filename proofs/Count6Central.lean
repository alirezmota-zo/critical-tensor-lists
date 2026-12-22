import EndpointUpper
/-! A uniformly sharpened estimate on all ordered weak compositions.
The exact cardinality bound uses stars and bars, then an elementary
central-binomial recurrence. No asymptotic estimates are assumed. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1500000

theorem starsBound (m K : ℕ) :
    (comps m K).card ≤ (m+K-1).choose K := by
  let enc (f : ↥(comps m K)) : Sym (Fin m) K :=
    (Sym.equivNatSum (Fin m) K).symm
      ⟨Finsupp.equivFunOnFinite.symm (fun i => (f.val i).val), by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simpa using (mem_filter.mp f.property).2⟩
  have inj : Function.Injective enc := by
    intro f g heq
    have e := (Sym.equivNatSum (Fin m) K).symm.injective heq
    have e' := Finsupp.equivFunOnFinite.symm.injective (congrArg Subtype.val e)
    exact Subtype.ext (funext fun i => Fin.ext (congrFun e' i))
  have h := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_coe,Sym.card_sym_eq_choose,Fintype.card_fin] at h
  exact h

theorem centerEstimate (n : ℕ) :
    ((n:ℝ)+1)*(n.centralBinom:ℝ)^2 ≤ (4^n : ℝ)^2 := by
  induction n with
  | zero => norm_num [Nat.centralBinom_zero]
  | succ n ih =>
    have e : ((n:ℝ)+1)*((n+1).centralBinom:ℝ) =
        2*(2*n+1)*(n.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have eq : ((n:ℝ)+2)*(2*(2*n+1))^2 ≤ 16*((n:ℝ)+1)^3 := by
      linarith only [show 0 ≤ (n:ℝ) by positivity]
    rw [Nat.cast_succ,pow_succ (4:ℝ)]
    apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+1)^2 by positivity)
    calc
      _ = ((n:ℝ)+2)*(((n:ℝ)+1)*((n+1).centralBinom:ℝ))^2 := by ring
      _ = ((n:ℝ)+2)*(2*(2*n+1))^2*(n.centralBinom:ℝ)^2 := by rw [e]; ring
      _ ≤ 16*((n:ℝ)+1)^3*(n.centralBinom:ℝ)^2 :=
        mul_le_mul_of_nonneg_right eq (sq_nonneg _)
      _ = (16*((n:ℝ)+1)^2)*(((n:ℝ)+1)*(n.centralBinom:ℝ)^2) := by ring
      _ ≤ (16*((n:ℝ)+1)^2)*(4^n : ℝ)^2 :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

theorem sharpComps (m K : ℕ) (hm : 0 < m) :
    ((comps m K).card : ℝ) ≤ 2*(2:ℝ)^(m+K)/Real.sqrt m := by
  let n := (m+K)/2
  have hh : m+K-1 ≤ 2*n := by unfold n; omega
  have hh' : 2*n ≤ m+K := by unfold n; omega
  have hb : ((comps m K).card : ℝ) ≤ (n.centralBinom:ℝ) := by
    exact_mod_cast (starsBound m K).trans
      ((Nat.choose_le_choose K hh).trans (Nat.choose_le_centralBinom K n))
  have hm' : (m:ℝ) ≤ 4*((n:ℝ)+1) := by
    exact_mod_cast (show m ≤ 4*(n+1) by omega)
  have hw : (4:ℝ)^n ≤ 2^(m+K) := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hh'
  rw [le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (n.centralBinom:ℝ)^2*(4*((n:ℝ)+1)) := by gcongr
    _ = 4*(((n:ℝ)+1)*(n.centralBinom:ℝ)^2) := by ring
    _ ≤ 4*(4^n : ℝ)^2 := by gcongr; exact centerEstimate n
    _ ≤ 4*((2:ℝ)^(m+K))^2 := by gcongr
    _ = _ := by ring

#print axioms starsBound
#print axioms centerEstimate
#print axioms sharpComps
end ArcCost.Endpoint
end
