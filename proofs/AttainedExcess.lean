import PhysicalCover
import Operational
open Finset Filter
noncomputable section
namespace ArcCost.Endpoint.Physical
set_option maxHeartbeats 1400000
variable (p : Physical) {a b n : ℕ} {L : Type} [Fintype L] [Nonempty L]

def excess (a b n : ℕ) (L : Type) : ℝ :=
  sInf {δ | p.feasible a b n L δ}

omit [Fintype L] in
lemma all {n : ℕ} (H : p.Match a b) : p.feasible a b n L p.Z := by
  apply p.fromIntervals H
  refine ⟨fun _ _ => 0,fun _ _ => p.Z,fun _ _ => ⟨le_rfl,p.Z_pos.le⟩,
    fun _ => ?_,fun _ h => ⟨Classical.arbitrary L,h⟩⟩
  simp

omit [Fintype L] [Nonempty L] in
lemma mono {x y : ℝ} (h : p.feasible a b n L x) (hxy : x ≤ y) :
    p.feasible a b n L y := by
  obtain ⟨X,Y,C,u,v,h⟩ := h
  exact ⟨X,Y,C,u,v,fun l => (h l).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hxy) (Nat.cast_nonneg _))⟩

lemma attained (H : p.Match a b) (hn : 0 < n) :
    p.feasible a b n L (p.excess a b n L) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let S := {δ | p.feasible a b n L δ}
  have ne : S.Nonempty := ⟨_,p.all H⟩
  apply closedBudget (fun _ => p.hξ.le) (fun _ => p.hζ.le)
  intro ε he
  obtain ⟨x,hx,lt⟩ := exists_lt_of_csInf_lt ne (show sInf S < sInf S + ε/n by
    exact lt_add_of_pos_right _ (by positivity))
  have g : p.feasible a b n L (p.excess a b n L + ε/n) := p.mono hx lt.le
  unfold feasible at g
  rw [← add_assoc,mul_add,mul_div_cancel₀ _ hn'.ne'] at g
  exact g

theorem excess_iff (H : p.Match a b) (hn : 0 < n) (x : ℝ) :
    p.excess a b n L ≤ x ↔ p.feasible a b n L x := by
  refine ⟨p.mono (p.attained H hn),fun h =>
    csInf_le (show BddBelow {δ | p.feasible a b n L δ} from ?_) h⟩
  exact ⟨0,fun _ hz => p.costZero hn H hz⟩

lemma C₀_pos : 0 < p.C₀ :=
  add_pos (mul_pos p.hξ p.P_pos) (mul_pos p.hζ p.hd)

theorem implementation (H : p.Match a b) (hn : 0 < n) {U : Type} [Fintype U] [Nontrivial U]
    (F : Type) [Field F] {A B C D : Fin n → U} (tree : SquareTree A B C D)
    {x : ℝ} (hx : 0 ≤ x) :
    let m := (n:ℝ)*(p.C₀+x)
    let Req := Fixed A B C D (fun _ => a) (fun _ => b) F (fun _ => p.ξ) (fun _ => p.ζ) L m
    let Flex := Flexible A B C D (fun _ => a) (fun _ => b) F (fun _ => p.ξ) (fun _ => p.ζ) L m
    (Req ↔ p.excess a b n L ≤ x) ∧ (Flex ↔ p.excess a b n L ≤ x) := by
  have h := operational (a:=fun _ => a) (b:=fun _ => b) (L:=L) F tree
    (fun _ => p.hξ.le) (fun _ => p.hζ.le)
    (show 0 ≤ (n:ℝ)*(p.C₀+x) from mul_nonneg (Nat.cast_nonneg _) (add_nonneg p.C₀_pos.le hx))
  exact ⟨h.1.trans (p.excess_iff H hn x).symm,h.2.trans (p.excess_iff H hn x).symm⟩

#print axioms attained
#print axioms excess_iff
#print axioms implementation
end ArcCost.Endpoint.Physical
end
