import PhysLimit

open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 1800000

theorem tensorCount (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2)
    {X : ℕ → ℝ} (g : Regime X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (F : Type) [Field F] (U : Type) [Fintype U] [Nontrivial U]
      (A B C D : Fin m → U), SquareTree A B C D →
    let S := p.tensorSizes F A B C D a b ((X m/m)^2)
    IsLeast S (sInf S) ∧ 0 < sInf S ∧
      |(log (↑(sInf S) : ℝ) - center6 m + (1/2)*log (X m) + rate6 p.c6*X m) /
        ((X m)^2/m) - coeff p.c6 (physicalD p)| < ε := by
  have t := Metric.tendsto_nhds.mp (physical p hk X g) ε he
  filter_upwards [g.positive,t,eventually_gt_atTop 0] with m hx hm mp
  intro F _ U _ _ A B C D tree
  dsimp only
  rw [p.tensorSizes_eq F H mp tree (sq_nonneg _)]
  have xp := zero_lt_one.trans_le hx
  have mi := Nat.sInf_mem (min6 mp (p.curve6 hk) (show 0 < (X m/m)^2 by positivity))
  refine ⟨⟨mi,fun _ hx' => Nat.sInf_le hx'⟩,?_,?_⟩
  · obtain ⟨L,i,⟨cov⟩,eq⟩ := mi
    obtain ⟨l,_⟩ := cov.covers (fun _ => 0) (fun _ => ⟨le_rfl,p.Z_pos.le⟩)
    have : Nonempty L := ⟨l⟩
    rw [eq]
    exact Fintype.card_pos
  · rw [Real.dist_eq] at hm
    exact hm

theorem operational (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) {L : ℕ → ℕ}
    (hl : ∀ᶠ m in atTop, 0 < L m)
    (hs : Regime (loss6 L)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (F : Type) [Field F] (U : Type)
        [Fintype U] [Nontrivial U] (A B C D : Fin m → U), SquareTree A B C D →
      let admissible := {δ : ℝ | 0 ≤ δ ∧
        Fixed A B C D (fun _ => a) (fun _ => b) F (fun _ => p.ξ) (fun _ => p.ζ)
          (Fin (L m)) (m*(p.C₀+δ))}
      let flexible := {δ : ℝ | 0 ≤ δ ∧
        Flexible A B C D (fun _ => a) (fun _ => b) F (fun _ => p.ξ) (fun _ => p.ζ)
          (Fin (L m)) (m*(p.C₀+δ))}
      admissible = flexible ∧ IsLeast admissible (sInf admissible) ∧
      0 < sInf admissible ∧
      |(rate6 p.c6*(m*sqrt (sInf admissible)) - loss6 L m + (1/2)*log (loss6 L m)) / ((loss6 L m)^2/m) -
        coeff p.c6 (physicalD p)/(rate6 p.c6)^2| < ε := by
  have hr := Metric.tendsto_nhds.mp (inversion p H hl hs (physical p hk)) ε he
  filter_upwards [hr,hl,eventually_gt_atTop 0] with m h l hm
  intro F _ U _ _ A B C D tree S T
  let E := p.excess a b m (Fin (L m))
  obtain ⟨he,hi⟩ := p.implementation6 H hm l F tree
  have eq : S = T := by
    ext δ
    exact and_congr_right fun hd' => (hi δ hd').1.trans (hi δ hd').2.symm
  have best : IsLeast S E := by
    refine ⟨⟨he.le,(hi E he.le).1.mpr le_rfl⟩,?_⟩
    intro x hx
    exact (hi x hx.1).1.mp hx.2
  refine ⟨eq,?_⟩
  rw [best.csInf_eq]
  rw [Real.dist_eq] at h
  exact ⟨best,he,h⟩

theorem inverse (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) {L : ℕ → ℕ}
    (hl : ∀ᶠ m in atTop, 0 < L m) (hs : Regime (loss6 L)) :
    Tendsto (fun m : ℕ =>
      (rate6 p.c6*(m*sqrt (p.E6 a b L m)) - loss6 L m + (1/2)*log (loss6 L m)) /
        ((loss6 L m)^2/m)) atTop (𝓝 (coeff p.c6 (physicalD p)/(rate6 p.c6)^2)) :=
  inversion p H hl hs (physical p hk)

theorem transition (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) {L : ℕ → ℕ}
    (hl : ∀ᶠ m in atTop, 0 < L m) (hd : Tendsto (loss6 L) atTop atTop)
    {t : ℝ} (ht : 0 < t)
    (hc : Tendsto (fun m : ℕ => (loss6 L m)^2/(m*log (loss6 L m))) atTop (𝓝 t)) :
    Tendsto (fun m : ℕ =>
      (rate6 p.c6*(m*sqrt (p.E6 a b L m)) - loss6 L m) / log (loss6 L m))
      atTop (𝓝 (-1/2 + t*coeff p.c6 (physicalD p)/(rate6 p.c6)^2)) :=
  crossover p H hl hd ht hc (physical p hk)

open IndependentR4
theorem example34 (X : ℕ → ℝ) (g : Regime X) :
    Tendsto (fun m => dev examplePrice.Z examplePrice.h examplePrice.c6 m (X m))
      atTop (𝓝 ((1887*log 2-550)/147)) := by
  rw [←coeff34]
  exact physical examplePrice price99.2 X g

#print axioms tensorCount
#print axioms operational
#print axioms inverse
#print axioms transition
#print axioms example34
end ArcCost.Endpoint.MD
end
