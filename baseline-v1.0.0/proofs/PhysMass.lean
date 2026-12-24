import PhysDefs
open Real MeasureTheory Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000
variable {m : ℕ} {L : Type} [Fintype L] {Z δ c D ε q γ : ℝ} {h : ℝ → ℝ}

def burden (c : ℝ) (s t : Vec m) (q : ℝ) := ∑ i, penalty c q (s i) (t i)

lemma imageBox (C : Cover m L Z δ h) (hz : 0 < Z) {F : ℝ → ℝ}
    (trial : Trial Z h c D ε γ q F) :
    (exp (sourceLog c D ε q))^m ≤ ∑ j, ∏ i, (F (C.lo j i) - F (C.hi j i)) := by
  classical
  let A : Vec m := fun _ => 0
  let B : Vec m := fun _ => exp (sourceLog c D ε q)
  let R (j : L) := Set.Icc (F ∘ C.hi j) (F ∘ C.lo j)
  have dom : Set.Icc A B ⊆ ⋃ j ∈ (univ : Finset L), R j := by
    intro x hx
    have pull (i : Fin m) : ∃ z ∈ Set.Icc 0 Z, F z = x i :=
      intermediate_value_Icc' hz.le trial.cont
        (show x i ∈ Set.Icc (F Z) (F 0) from
          ⟨trial.zero.le.trans (hx.1 i),(hx.2 i).trans trial.source⟩)
    choose z zp ze using pull
    obtain ⟨j,hit⟩ := C.covers z zp
    apply Set.mem_biUnion (mem_univ j)
    have a (i : Fin m) := C.valid j i
    constructor
    · intro i
      rw [← ze]
      exact trial.anti (zp i).1 ((a i).1.trans (a i).2) (hit i).2
    · intro i
      rw [← ze]
      exact trial.anti (a i).1 (zp i).1 (hit i).1
  have hk : IsCompact (⋃ j ∈ (univ : Finset L), R j) :=
    univ.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_Icc)
  have s := (measureReal_mono (μ := volume) dom hk.measure_lt_top.ne).trans (measureReal_biUnion_finset_le _ _)
  rw [rectVolume (show A ≤ B from fun _ => (exp_pos _).le)] at s
  simp only [A,B,sub_zero,prod_const,card_univ,Fintype.card_fin] at s
  refine s.trans (sum_le_sum fun j _ => ?_)
  have hn (i : Fin m) := (C.valid j i).1
  exact (rectVolume (show F ∘ C.hi j ≤ F ∘ C.lo j from fun i =>
    trial.anti (hn i) ((hn i).trans (C.valid j i).2) (C.valid j i).2)).le


lemma pressure (C : Cover m L Z δ h) (hz : 0 < Z) {F : ℝ → ℝ}
    (trial : Trial Z h c D ε γ q F) :
    exp (m*log 4-m*(q*δ+(3*(log 2)^2*c/q-(reward c D-2*ε)/q^2))) ≤
      ∑ j, exp (-γ*burden c (C.lo j) (C.hi j) q) := by
  have hq := trial.price
  let V := m*(q*δ+ε/q^2-log 4)
  have s : (exp (sourceLog c D ε q))^m ≤ exp V * ∑ j, exp (-γ*burden c (C.lo j) (C.hi j) q) := by
    rw [mul_sum]
    apply (imageBox C hz trial).trans
    apply sum_le_sum
    intro j _
    have t (i : Fin m) : F (C.lo j i) - F (C.hi j i) ≤
        exp (q*(C.hi j i-h (C.lo j i))+ε/q^2-γ*penalty c q (C.lo j i) (C.hi j i) -log 4) := by
      rw [Real.exp_sub,exp_log (by norm_num : (0:ℝ)<4),div_eq_inv_mul]
      simpa only [one_div] using trial.cell _ _ (C.valid j i).1 (C.valid j i).2
    have a (i : Fin m) := C.valid j i
    refine (prod_le_prod₀ (fun i _ => sub_nonneg.mpr
      (trial.anti (a i).1 ((a i).1.trans (a i).2) (a i).2)) (fun i _ => t i)).trans ?_
    unfold burden V
    rw [← exp_sum,← exp_add,exp_le_exp,sum_sub_distrib,sum_sub_distrib,
      sum_add_distrib,← mul_sum,← mul_sum,sum_const,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (C.cost j) hq.le]
  apply le_of_mul_le_mul_left _ (exp_pos V)
  rw [← exp_add,show V+((m:ℝ)*log 4-m*(q*δ+(3*(log 2)^2*c/q-(reward c D-2*ε)/q^2)))=(m:ℝ)*(sourceLog c D ε q) by unfold V sourceLog; ring,
    exp_nat_mul]
  exact s
#print axioms imageBox
#print axioms pressure
end ArcCost.Endpoint.MD
end

