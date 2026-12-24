import Select
import OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.ShortenPrice
open OAI.LinearAlgebra.SpectralBooks SiteTensor Finset
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1500000
open scoped Classical
variable {U F E H J X : Type} [Fintype U] [Nonempty U] [Field F] [Fintype E] [Fintype H]
  [MetricSpace X] [Fintype J] [Nonempty J]
def net (G : PortGraph U E) (F : Type) [Field F] (d : E → ℕ) :=
  G.rawWiring F (fun e => Fin (d e))
def length (G : PortGraph U E) (p : U → X) (d : E → ℕ) :=
  ∑ e, dist (p (G.tail e)) (p (G.head e)) * Real.logb 2 (d e)
def forwarding (G : PortGraph U E) (p q : U → X) (d : E → ℕ) :=
  ∑ e, (dist (p (G.tail e)) (q (G.tail e)) + dist (p (G.head e)) (q (G.head e)))
    * Real.logb 2 (d e)
omit [Fintype U] [Nonempty U] in
lemma nz (G : PortGraph U E) (d : E → ℕ) (hd : ∀ e, 0 < d e) :
    (net G F d).coeff ≠ 0 := by
  intro h
  have b := congrFun h (fun _ j => ⟨0,hd j.val.1⟩)
  simp [net,PortGraph.rawWiring,PortGraph.wiring] at b
  exact one_ne_zero b

theorem netPrice (P : SpectralPlacementPrices F X) (G : PortGraph U E)
    (p : U → X) (d : E → ℕ) (hd : ∀ e, 0 < d e) :
    P.price (net G F d) p = length G p d := by
  let R (e : E) := G.edgeRaw F (fun e => Fin (d e)) e
  have ne (e) : ofRaw (R e) ≠ 0 := by
    apply mt (ofRaw_eq_zero_iff _).mp
    apply (Raw.group_ne_zero_iff _ _).mpr
    intro h
    have u := congrFun h (fun _ => (⟨0,hd e⟩ : Fin (d e)))
    rw [Raw.diagonal_coeff_at 0] at u
    simp at u
    exact one_ne_zero u
  let v (e) : NP U F := Additive.ofMul ⟨ofRaw (R e),ne e⟩
  obtain ⟨g,_,hg⟩ := P.exists_spectralPrice_of_placement p
  have f (e) : g (v e) = dist (p (G.tail e)) (p (G.head e)) * Real.logb 2 (d e) := by
    rw [← classPrice_eq g (v e)]
    change classPrice g (ofRaw (R e)) = _
    rw [← hg]
    unfold R PortGraph.edgeRaw
    rw [← P.group,P.placed_diagonal_pair]
    rfl
  have eq : ofRaw (net G F d) = classOfProduct (∑ e, v e) := by
    unfold net
    rw [PortGraph.ofRaw_rawWiring]
    exact (clsum v).symm
  rw [hg,eq,classPrice_eq,map_sum]
  exact sum_congr rfl fun e _ => f e

omit [Nonempty U] in
lemma moveCost (G : PortGraph U E) (d : E → ℕ) (hd : ∀ e, 0 < d e) (p q : U → X) :
    ∑ u, dist (p u) (q u) * Real.logb 2 (Fintype.card ((net G F d).Leg u)) =
      forwarding G p q d := by
  let a (z : E × Bool) := G.vertex z.1 z.2
  let v (z : E × Bool) := dist (p (a z)) (q (a z))*Real.logb 2 (d z.1)
  have h (u) : dist (p u) (q u) * Real.logb 2 (Fintype.card ((net G F d).Leg u)) =
      ∑ z : {z // a z = u}, v z.val := by
    change dist (p u) (q u) * Real.logb 2 (Fintype.card (G.State (fun e => Fin (d e)) u)) = _
    simp only [PortGraph.State,Fintype.card_pi,Fintype.card_fin,Nat.cast_prod,Real.logb]
    rw [Real.log_prod (fun i _ => by exact_mod_cast (hd i.val.1).ne'),Finset.sum_div,Finset.mul_sum]
    apply sum_congr rfl
    intro z _
    unfold v
    rw [show a z.val = u from z.property]
    rfl
  simp only [h]
  rw [Fintype.sum_fiberwise a v,Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool,add_comm,add_mul]
  rfl

lemma selectTerm (P : SpectralPlacementPrices F X) (p : U → X) :
    ∃ c : ℝ, 0 ≤ c ∧ c = P.price (Raw.diagonal U F (Fin 2)) p ∧ ∀ {J : Type} [Fintype J] [Nonempty J] (T : Raw.{0} U F)
      (Z : J → (∀ u, T.Leg u) → F), T.coeff ≠ 0 → T.coeff = ∑ j, Z j →
      ∃ j, P.price T p ≤ P.price { T with coeff := Z j } p + c*Real.logb 2 (Fintype.card J) := by
  rcases P.all_zero_or_normalized_at p with h|⟨φ,c,hc,h⟩
  · exact ⟨0,le_rfl,by rw [h],fun {_} _ _ _ _ _ _ => ⟨Classical.arbitrary _,by simp [h]⟩⟩
  refine ⟨c,hc.le,?_,?_⟩
  · rw [h,rawLogPrice,ofRaw_diagonal_fin_eq_natCast]
    change c = c * Real.logb 2 (normalizedSpectrum.toRingHom φ ((2:ℕ) : TC U F) : ℝ)
    rw [map_natCast]
    norm_num [Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  intro J _ _ T Z hn he
  obtain ⟨j,_,hj⟩ := ordinary_sum_logb_le φ Z (he ▸ hn) hc.le
  rw [← he] at hj
  exact ⟨j,by rw [h,h]; exact hj⟩

theorem transportConverse (P : SpectralPlacementPrices F X) (p : U → X) :
    ∃ c : ℝ, 0 ≤ c ∧ c = P.price (Raw.diagonal U F (Fin 2)) p ∧ ∀ {J : Type} [Fintype J] [Nonempty J]
      (G : PortGraph U E) (d : E → ℕ) (S : PortGraph U H) (b : J → H → ℕ),
      (∀ e, 0 < d e) → (∀ j e, 0 < b j e) →
      (∃ Z : J → (∀ u, (net G F d).Leg u) → F, (net G F d).coeff = ∑ j, Z j ∧
        ∀ j, ofRaw { net G F d with coeff := Z j } ≤ ofRaw (net S F (b j))) →
      ∃ j, ∀ q : U → X, length G p d ≤
        length S q (b j)+forwarding G p q d+c*Real.logb 2 (Fintype.card J) := by
  obtain ⟨c,hc,ce,h⟩ := selectTerm P p
  refine ⟨c,hc,ce,?_⟩
  intro J _ _ G d S b hd hb hZ
  obtain ⟨Z,he,hr⟩ := hZ
  obtain ⟨j,hj⟩ := h _ Z (nz G d hd) he
  let T := { net G F d with coeff := Z j }
  refine ⟨j,fun q => ?_⟩
  have s : P.price T q ≤ P.price (net S F (b j)) q :=
    P.placed_mono q (ofRaw_le_iff.mp (hr j))
  have t := P.transport T p q
  rw [Real.dist_eq] at t
  rw [← netPrice P G p d hd,← netPrice P S q _ (hb j),← moveCost (F:=F) G d hd p q]
  exact hj.trans (add_le_add (by
    change P.price T p ≤ P.price (net S F (b j)) q + ∑ u, dist (p u) (q u) *
      Real.logb 2 (Fintype.card (T.Leg u))
    linarith only [s,(abs_le.mp t).2]) (le_refl _))

#print axioms transportConverse
end ArcCost
end
