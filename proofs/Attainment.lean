import Inflation
open Finset Filter Topology
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1600000
variable {I L : Type} [Fintype I] [Fintype L]
def BoxAt (a b : I → ℕ) (p q : I → ℝ) (L : Type) (M : ℝ) : Prop :=
  ∃ X Y : L → I → ℝ, Cover a b X Y ∧
    (∀ l i, 0 ≤ X l i) ∧ (∀ l i, 0 ≤ Y l i) ∧
    ∀ l, priceBox p q (X l) (Y l) ≤ M

abbrev Table (L I : Type) := (L → I → ℝ) × (L → I → ℝ)
def ceilingBox (a b : I → ℕ) (L : Type) : Table L I :=
  (fun _ i => (a i:ℝ)+b i,fun _ i => (a i:ℝ)+b i)

omit [Fintype L] in
lemma bounded {a b : I → ℕ} {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    {M : ℝ} (h : BoxAt a b p q L M) :
    ∃ z ∈ Set.Icc (0 : Table L I) (ceilingBox a b L),
      Cover a b z.1 z.2 ∧ ∀ l, priceBox p q (z.1 l) (z.2 l) ≤ M := by
  obtain ⟨x,y,c,u,v,w⟩ := h
  let s := ceilingBox a b L
  refine ⟨(x ⊓ s.1,y ⊓ s.2),⟨⟨?_,?_⟩,⟨inf_le_right,inf_le_right⟩⟩,?_,?_⟩
  · exact fun l i => le_min (u l i) (by dsimp [s,ceilingBox]; positivity)
  · exact fun l i => le_min (v l i) (by dsimp [s,ceilingBox]; positivity)
  · intro f g h
    obtain ⟨l,hl⟩ := c f g h
    exact ⟨l,fun i => ⟨le_min (hl i).1 (h i).2.2.1,le_min (hl i).2 (h i).2.2.2.1⟩⟩
  · intro l
    apply le_trans _ (w l)
    exact sum_le_sum fun i _ => add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (hp i))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (hq i))

omit [Fintype I] in
lemma closedCover (a b : I → ℕ) :
    IsClosed {z : Table L I | Cover a b z.1 z.2} := by
  have u (f g : I → ℝ) : IsClosed {z : Table L I | ∃ l, ∀ i, f i ≤ z.1 l i ∧ g i ≤ z.2 l i} := by
    simp only [Set.ofPred_exists,Set.ofPred_forall,Set.ofPred_and]
    exact isClosed_iUnion_of_finite fun l => isClosed_iInter fun i =>
      (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop))
  unfold Cover
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun g => isClosed_iInter fun _ => u f g

theorem closedBudget {a b : I → ℕ} {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    {M : ℝ} (h : ∀ ε : ℝ, 0 < ε → BoxAt a b p q L (M+ε)) : BoxAt a b p q L M := by
  let d (j : ℕ) := 1/((j:ℝ)+1)
  choose z hz hc hw using fun j => bounded hp hq (h (d j) (by unfold d; positivity))
  obtain ⟨t,ht,r,hr,g⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : Table L I)
    (ceilingBox a b L))).tendsto_subseq hz
  have cov : Cover a b t.1 t.2 :=
    (closedCover a b).mem_of_tendsto g (Eventually.of_forall fun j => hc (r j))
  refine ⟨t.1,t.2,cov,ht.1.1,ht.1.2,fun l => ?_⟩
  have cnt : Continuous (fun t : Table L I => priceBox p q (t.1 l) (t.2 l)) := by
    unfold priceBox; fun_prop
  have d0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have dh := (tendsto_const_nhds (x:=M)).add (d0.comp hr.tendsto_atTop)
  rw [add_zero] at dh
  exact le_of_tendsto_of_tendsto (cnt.continuousAt.tendsto.comp g) dh
    (Eventually.of_forall fun j => hw (r j) l)
#print axioms closedBudget
end ArcCost
end
