import EndpointMinimum
/-! Product mass on exact covers. Every price tests the same boxes. -/
open Real MeasureTheory Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1700000
variable {m : ℕ} {L : Type} [Fintype L] {Z δ q γ lam β : ℝ} {h : ℝ → ℝ}

def dev6 (x : ℝ) := min 1 ((x-log 2)^2)
lemma dev6_nonneg (x : ℝ) : 0 ≤ dev6 x := le_min zero_le_one (sq_nonneg _)

def stress (s t : Vec m) (q : ℝ) := ∑ i, dev6 (q*(t i-s i))

structure Trial6 (Z : ℝ) (h : ℝ → ℝ) (q γ β lam : ℝ) (F : ℝ → ℝ) : Prop where
  price : 0 < q
  anti : AntitoneOn F (Set.Ici 0)
  cont : ContinuousOn F (Set.Icc 0 Z)
  zero : F Z = 0
  source : exp (-lam/q) ≤ F 0
  cell : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    F s - F t ≤ (1/4)*exp (q*(t-h s)+β/q - γ*min 1 ((q*(t-s)-log 2)^2))

lemma imageBox6 (C : Cover m L Z δ h) (hz : 0 < Z) {F : ℝ → ℝ}
    (trial : Trial6 Z h q γ β lam F) :
    (exp (-lam/q))^m ≤ ∑ j, ∏ i, (F (C.lo j i) - F (C.hi j i)) := by
  classical
  let A : Vec m := fun _ => 0
  let B : Vec m := fun _ => exp (-lam/q)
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


lemma pressure6 (C : Cover m L Z δ h) (hz : 0 < Z) {F : ℝ → ℝ}
    (trial : Trial6 Z h q γ β lam F) :
    exp (m*log 4-m*(q*δ+(lam+β)/q)) ≤
      ∑ j, exp (-γ*stress (C.lo j) (C.hi j) q) := by
  have hq := trial.price
  let V := m*(q*δ+β/q-log 4)
  have s : (exp (-lam/q))^m ≤ exp V * ∑ j, exp (-γ*stress (C.lo j) (C.hi j) q) := by
    rw [mul_sum]
    apply (imageBox6 C hz trial).trans
    apply sum_le_sum
    intro j _
    have t (i : Fin m) : F (C.lo j i) - F (C.hi j i) ≤
        exp (q*(C.hi j i-h (C.lo j i))+β/q-γ*dev6 (q*(C.hi j i-C.lo j i)) -log 4) := by
      rw [Real.exp_sub,exp_log (by norm_num : (0:ℝ)<4),div_eq_inv_mul]
      simpa only [one_div,dev6] using trial.cell _ _ (C.valid j i).1 (C.valid j i).2
    have a (i : Fin m) := C.valid j i
    refine (prod_le_prod₀ (fun i _ => sub_nonneg.mpr
      (trial.anti (a i).1 ((a i).1.trans (a i).2) (a i).2)) (fun i _ => t i)).trans ?_
    unfold stress V
    rw [← exp_sum,← exp_add,exp_le_exp,sum_sub_distrib,sum_sub_distrib,
      sum_add_distrib,← mul_sum,← mul_sum,sum_const,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (C.cost j) hq.le]
  apply le_of_mul_le_mul_left _ (exp_pos V)
  rw [← exp_add,show V+((m:ℝ)*log 4-m*(q*δ+(lam+β)/q))=(m:ℝ)*(-lam/q) by unfold V; ring,
    exp_nat_mul]
  exact s
#print axioms imageBox6
#print axioms pressure6
end ArcCost.Endpoint
end
