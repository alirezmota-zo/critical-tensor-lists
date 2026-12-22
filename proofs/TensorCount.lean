import Rates
open Filter Topology Real
noncomputable section
namespace ArcCost.Endpoint.Physical
set_option maxHeartbeats 1200000
variable (p : Physical) {a b n : ℕ} {U : Type} [Fintype U] [Nontrivial U]
  (F : Type) [Field F] {A B C D : Fin n → U}

def tensorSizes (A B C D : Fin n → U) (a b : ℕ) (δ : ℝ) : Set ℕ :=
  {l | 0 < l ∧ Fixed A B C D (fun _ => a) (fun _ => b) F
    (fun _ => p.ξ) (fun _ => p.ζ) (Fin l) (n*(p.C₀+δ))}

theorem tensorSizes_eq (H : p.Match a b) (hn : 0 < n)
    (tree : SquareTree A B C D) {δ : ℝ} (hd : 0 ≤ δ) :
    p.tensorSizes F A B C D a b δ = sizes p.Z p.h n δ := by
  ext l
  change (0 < l ∧ _) ↔ _
  constructor
  · rintro ⟨hl,h⟩
    let _ : NeZero l := ⟨hl.ne'⟩
    have v := (p.implementation (L:=Fin l) H hn F tree hd).1.mp h
    have c := p.toIntervals H ((p.excess_iff H hn _).mp v)
    exact ⟨Fin l,inferInstance,c,(Fintype.card_fin _).symm⟩
  · rintro ⟨J,u,⟨c⟩,rfl⟩
    obtain ⟨j,_⟩ := c.covers (fun _ => 0) (fun _ => ⟨le_rfl,p.Z_pos.le⟩)
    have : Nonempty J := ⟨j⟩
    let e := (Fintype.equivFin J).symm
    let c' : Cover n (Fin (Fintype.card J)) p.Z δ p.h :=
      ⟨c.lo ∘ e,c.hi ∘ e,fun i => c.valid (e i),fun i => c.cost (e i),by
        intro z hz
        obtain ⟨k,hk⟩ := c.covers z hz
        exact ⟨e.symm k,by simpa using hk⟩⟩
    exact ⟨Fintype.card_pos,(p.implementation (L:=Fin (Fintype.card J)) H hn F tree hd).1.mpr
      ((p.excess_iff H hn _).mpr (p.fromIntervals H c'))⟩

theorem uniformTensorCount (H : p.Match a b) (ε : ℝ) (he : 0 < ε) :
    ∃ n₀ : ℕ, ∃ T : ℝ, ∀ m ≥ n₀, ∀ x ≥ T,
      ∀ (V : Type) [Fintype V] [Nontrivial V] (A B C D : Fin m → V), SquareTree A B C D →
      let c := entropy (p.κ-1)
      let N := sInf (p.tensorSizes F A B C D a b (cap x))
      (m:ℝ)*(c-ε)+x ≤ Real.log N ∧ Real.log N ≤ (m:ℝ)*(c+ε)+x := by
  obtain ⟨k,T,h⟩ := p.joint ε he
  refine ⟨k+1,T,?_⟩
  intro m hm x hx V u v A B C D tree
  have g := h m (by omega) x hx
  dsimp only
  rw [p.tensorSizes_eq (δ:=cap x) F H (by omega) tree (exp_pos _).le]
  exact g

theorem attainmentAndThreshold (H : p.Match a b) (hn : 0 < n)
    (tree : SquareTree A B C D) (l : ℕ) (hl : 0 < l) :
    let E := p.excess a b n (Fin l)
    0 < E ∧ l ∈ p.tensorSizes F A B C D a b E ∧
      ∀ δ : ℝ, 0 ≤ δ → (l ∈ p.tensorSizes F A B C D a b δ ↔ E ≤ δ) := by
  let _ : NeZero l := ⟨hl.ne'⟩
  have g := p.positive (L:=Fin l) H hn
  exact ⟨g,⟨hl,(p.implementation (L:=Fin l) H hn F tree g.le).1.mpr le_rfl⟩,
    fun _ hd => ⟨fun h => (p.implementation (L:=Fin l) H hn F tree hd).1.mp h.2,
      fun h => ⟨hl,(p.implementation (L:=Fin l) H hn F tree hd).1.mpr h⟩⟩⟩

#print axioms tensorSizes_eq
#print axioms uniformTensorCount
#print axioms attainmentAndThreshold
end ArcCost.Endpoint.Physical
end
