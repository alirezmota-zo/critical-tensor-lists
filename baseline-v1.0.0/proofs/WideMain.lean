import WideWindow
import WideInverse
import AuditBridge
import OperationalInverse
import R4Inverse

open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.Wide
set_option maxHeartbeats 1800000

theorem physical (p : Physical) (hk : p.κ = 2) : WideLaw p.Z p.c6 p.h := by
  obtain ⟨_,_,hd,hz,hh⟩ := cubicArc6 p hk
  exact combine (p.curve6 hk) hd hz hh

theorem tensorCount (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) :
    ∃ t R : ℝ, 0 < t ∧ 0 < R ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x ≤ t*m →
      ∀ (F : Type) [Field F] (U : Type) [Fintype U] [Nontrivial U]
        (A B C D : Fin m → U), SquareTree A B C D →
      |log (↑(sInf (p.tensorSizes F A B C D a b ((x/m)^2))) : ℝ) -
        center6 m + (1/2)*log x + rate6 p.c6*x| ≤ R*(1+x^2/m) := by
  obtain ⟨t,R,ht,hR,u⟩ := physical p hk
  refine ⟨t,R,ht,hR,?_⟩
  filter_upwards [u,eventually_gt_atTop 0] with m hm mp
  intro x hx hx' F f U fu nu A B C D tree
  rw [p.tensorSizes_eq F H mp tree (sq_nonneg _)]
  exact hm x hx hx'

theorem inverse (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) {L : ℕ → ℕ}
    (hl : ∀ᶠ m in atTop, 0 < L m)
    (hd : Tendsto (loss6 L) atTop atTop)
    (hs : Tendsto (fun m : ℕ => loss6 L m / m) atTop (𝓝 0)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ m : ℕ in atTop,
      |rate6 p.c6*(m*sqrt (p.E6 a b L m)) - loss6 L m + (1/2)*log (loss6 L m)| ≤
        B*(1+(loss6 L m)^2/m) :=
  invertWide p H hl hd hs (physical p hk)

theorem boundedInverse (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) {L : ℕ → ℕ}
    (hl : ∀ᶠ m in atTop, 0 < L m)
    (hd : Tendsto (loss6 L) atTop atTop)
    {C : ℝ} (hc : ∀ᶠ m : ℕ in atTop, (loss6 L m)^2 ≤ C*m) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m : ℕ in atTop,
      |rate6 p.c6*(m*sqrt (p.E6 a b L m)) - loss6 L m + (1/2)*log (loss6 L m)| ≤ A :=
  invertWideBounded p H hl hd hc (physical p hk)

theorem logSlope (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) {L : ℕ → ℕ}
    (hl : ∀ᶠ m in atTop, 0 < L m)
    (hd : Tendsto (loss6 L) atTop atTop)
    (hsmall : Tendsto (fun m : ℕ => (loss6 L m)^2/(m*log (loss6 L m))) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ =>
      (rate6 p.c6*(m*sqrt (p.E6 a b L m)) - loss6 L m) / log (loss6 L m))
      atTop (𝓝 (-(1/2))) :=
  invertWideSlope p H hl hd hsmall (physical p hk)

theorem operational (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) {L : ℕ → ℕ}
    (hl : ∀ᶠ m in atTop, 0 < L m)
    (hd : Tendsto (loss6 L) atTop atTop)
    (hs : Tendsto (fun m : ℕ => loss6 L m / m) atTop (𝓝 0)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ m : ℕ in atTop, ∀ (F : Type) [Field F] (U : Type)
        [Fintype U] [Nontrivial U] (A B C D : Fin m → U), SquareTree A B C D →
      let admissible := {δ : ℝ | 0 ≤ δ ∧
        Fixed A B C D (fun _ => a) (fun _ => b) F (fun _ => p.ξ) (fun _ => p.ζ)
          (Fin (L m)) (m*(p.C₀+δ))}
      let flexible := {δ : ℝ | 0 ≤ δ ∧
        Flexible A B C D (fun _ => a) (fun _ => b) F (fun _ => p.ξ) (fun _ => p.ζ)
          (Fin (L m)) (m*(p.C₀+δ))}
      admissible = flexible ∧ IsLeast admissible (sInf admissible) ∧
      0 < sInf admissible ∧
      |rate6 p.c6*(m*sqrt (sInf admissible)) - loss6 L m + (1/2)*log (loss6 L m)| ≤
        R*(1+(loss6 L m)^2/m) := by
  obtain ⟨R,hR,hr⟩ := inverse p H hk hl hd hs
  refine ⟨R,hR,?_⟩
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
  exact ⟨best,he,h⟩

#print axioms physical
#print axioms tensorCount
#print axioms inverse
#print axioms boundedInverse
#print axioms logSlope
#print axioms operational
end ArcCost.Endpoint.Wide
end
