import EndpointSlope
import Attainment
open Finset
noncomputable section
namespace ArcCost.Endpoint.Physical
set_option maxHeartbeats 1400000
variable (p : Physical) {a b n : ℕ} {L : Type}

/-- Identify the physical arc by its sum and squared radius. -/
structure Match (p : Physical) (a b : ℕ) : Prop where
  total : p.P = (a:ℝ)+b
  radius : p.P^2+p.d^2 = 2*((a:ℝ)^2+(b:ℝ)^2)

theorem fromDemands (ht : p.P = (a:ℝ)+b) (hu : p.d = |(a:ℝ)-b|) :
    p.Match a b := by
  refine ⟨ht,?_⟩
  rw [ht,hu,sq_abs]
  ring

theorem matchOn (H : p.Match a b) (X Y : ℝ) :
    On a b X Y ↔ p.OnArc X Y := by
  unfold On OnArc
  rw [← H.total,← H.radius]
  constructor
  · rintro ⟨u,v,x,y,w⟩
    have h₁ := pow_le_pow_left₀ u x 2
    have h₂ := pow_le_pow_left₀ v y 2
    exact ⟨⟨by nlinarith [p.hd],x⟩,⟨by nlinarith [p.hd],y⟩,w⟩
  · rintro ⟨⟨s,x⟩,⟨t,y⟩,w⟩
    exact ⟨p.hd.le.trans s,p.hd.le.trans t,x,y,w⟩

def feasible (a b n : ℕ) (L : Type) (δ : ℝ) : Prop :=
  BoxAt (fun _ : Fin n => a) (fun _ => b) (fun _ => p.ξ) (fun _ => p.ζ) L
    (n*(p.C₀+δ))

def fiber (X Y : ℝ) : Set ℝ := {z | z ∈ Set.Icc 0 p.Z ∧ p.g z ≤ X ∧ p.y z ≤ Y}

lemma ends (X Y : ℝ) (ne : (p.fiber X Y).Nonempty) :
    ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ (t-p.h s) ≤ p.ξ*X + p.ζ*Y - p.C₀ ∧
      ∀ z ∈ p.fiber X Y, s ≤ z ∧ z ≤ t := by
  have hy : Continuous p.y := by unfold y; fun_prop
  have hg : Continuous p.g := by unfold g; fun_prop
  have cp : IsCompact (p.fiber X Y) := isCompact_Icc.inter_right
    ((isClosed_le hg continuous_const).inter (isClosed_le hy continuous_const))
  obtain ⟨s,hs,hm⟩ := cp.exists_isMinOn ne continuousOn_id
  obtain ⟨t,ht,hn⟩ := cp.exists_isMaxOn ne continuousOn_id
  refine ⟨s,t,hs.1.1,hm ht,?_,fun _ hz => ⟨hm hz,hn hz⟩⟩
  rw [← p.price hs.1.2 t]
  exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left hs.2.1 p.hξ.le)
    (mul_le_mul_of_nonneg_left ht.2.2 p.hζ.le)) le_rfl

lemma costZero {δ : ℝ} (hn : 0 < n) (H : p.Match a b)
    (fe : p.feasible a b n L δ) : 0 ≤ δ := by
  obtain ⟨X,Y,c,_,_,cost⟩ := fe
  obtain ⟨l,h⟩ := c (fun _ => p.g 0) (fun _ => p.y 0)
    (fun _ => (p.matchOn H _ _).mpr (p.onArc ⟨le_rfl,p.Z_pos.le⟩))
  have v := calc
    (n:ℝ)*p.C₀ = ∑ _ : Fin n, p.C₀ := by simp
    _ ≤ priceBox (fun _ => p.ξ) (fun _ => p.ζ) (X l) (Y l) := by
      refine sum_le_sum fun i _ => ?_
      simpa [C₀,y] using add_le_add (mul_le_mul_of_nonneg_left (h i).1 p.hξ.le)
        (mul_le_mul_of_nonneg_left (h i).2 p.hζ.le)
    _ ≤ _ := cost l
  have := le_of_mul_le_mul_left v (by positivity)
  linarith only [this]

theorem toIntervals {δ : ℝ} (H : p.Match a b)
    (fe : p.feasible a b n L δ) : Nonempty (Cover n L p.Z δ p.h) := by
  classical
  obtain ⟨X,Y,c,_,_,cost⟩ := fe
  have cover (z : Vec n) (hz : ∀ i, z i ∈ Set.Icc 0 p.Z) :
      ∃ l, ∀ i, z i ∈ p.fiber (X l i) (Y l i) := by
    obtain ⟨l,hl⟩ := c (p.g ∘ z) (p.y ∘ z)
      (fun i => (p.matchOn H _ _).mpr (p.onArc (hz i)))
    exact ⟨l,fun i => ⟨hz i,hl i⟩⟩
  obtain ⟨j,hj⟩ := cover (fun _ => 0) (fun _ => ⟨le_rfl,p.Z_pos.le⟩)
  let good (l : L) := ∀ i, (p.fiber (X l i) (Y l i)).Nonempty
  let r (l : L) := if good l then l else j
  have hits (l : L) : good (r l) := by
    unfold r
    split
    · assumption
    · exact fun i => ⟨0,hj i⟩
  choose s t hs using fun l i => p.ends (X (r l) i) (Y (r l) i) (hits l i)
  refine ⟨⟨s,t,fun l i => ⟨(hs l i).1,(hs l i).2.1⟩,?_,?_⟩⟩
  · intro l
    have w := sum_le_sum (s:=univ) (fun i _ => (hs l i).2.2.1)
    rw [sum_sub_distrib]
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at w
    have u := cost (r l)
    unfold priceBox at u
    linarith only [w,u]
  · intro z hz
    obtain ⟨l,hl⟩ := cover z hz
    have e : r l = l := ite_eq_left (show good l from fun i => ⟨z i,hl i⟩)
    exact ⟨l,fun i => (hs l i).2.2.2 _ (by rw [e]; exact hl i)⟩

theorem fromIntervals {δ : ℝ} (H : p.Match a b)
    (C : Cover n L p.Z δ p.h) : p.feasible a b n L δ := by
  classical
  obtain ⟨j,hj⟩ := C.covers (fun _ => 0) (fun _ => ⟨le_rfl,p.Z_pos.le⟩)
  let good (l : L) := ∀ i, C.lo l i ≤ p.Z
  let r (l : L) := if good l then l else j
  have hits (l : L) : good (r l) := by
    unfold r
    split
    · assumption
    · exact fun i => (hj i).1.trans p.Z_pos.le
  have valid (l : L) (i : Fin n) : C.lo (r l) i ∈ Set.Icc 0 p.Z :=
    ⟨(C.valid _ _).1,hits l i⟩
  refine ⟨fun l i => p.g (C.lo (r l) i),fun l i => p.y (C.hi (r l) i),?_,
    fun l i => p.hd.le.trans (p.onArc (valid l i)).1.1,
    fun l i => (p.hd.le.trans (p.y_mem (valid l i)).1).trans
      (p.y_strict.monotone (C.valid _ _).2),?_⟩
  · intro x y hxy
    choose z hz hg hy using fun i =>
      (p.arc_iff _ _).mp ((p.matchOn H _ _).mp (hxy i))
    obtain ⟨l,hl⟩ := C.covers z hz
    have e : r l = l := ite_eq_left (show good l from fun i => (hl i).1.trans (hz i).2)
    refine ⟨l,fun i => ?_⟩
    rw [← hg,← hy]
    exact (p.inBox (valid l i) (hz i)).mpr (by rw [e]; exact hl i)
  · intro l
    have w := C.cost (r l)
    simp_rw [← fun i => p.price (hits l i) (C.hi (r l) i)] at w
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at w
    unfold priceBox
    linarith only [w]

theorem intervals {δ : ℝ} (H : p.Match a b) :
    p.feasible a b n L δ ↔ Nonempty (Cover n L p.Z δ p.h) :=
  ⟨p.toIntervals H, fun ⟨C⟩ => p.fromIntervals H C⟩
#print axioms intervals
#print axioms costZero
end ArcCost.Endpoint.Physical
end
