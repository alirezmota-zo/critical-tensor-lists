import EndpointMinimum

/-! Anisotropic physical arc. The supporting-line extension outside the arc
ensures the same slope hypothesis for an untrimmed geometric mesh. -/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1500000

structure Physical where
  P : ℝ
  d : ℝ
  ξ : ℝ
  ζ : ℝ
  hd : 0 < d
  hdP : d < P
  hξ : 0 < ξ
  hζ : 0 < ζ
  hκ : 1 < ξ*d/(ζ*P)

namespace Physical
variable (p : Physical)

def κ : ℝ := p.ξ*p.d/(p.ζ*p.P)
def Z : ℝ := p.ζ*(p.P-p.d)
def C₀ : ℝ := p.ξ*p.P + p.ζ*p.d
def y (z : ℝ) : ℝ := p.d + z/p.ζ
def zOf (Y : ℝ) : ℝ := p.ζ*(Y-p.d)
def g (z : ℝ) : ℝ := Real.sqrt (p.P^2+p.d^2-(p.y z)^2)
def h (z : ℝ) : ℝ := if z ≤ p.Z then p.ξ*(p.P-p.g z) else p.κ*z
def OnArc (X Y : ℝ) : Prop :=
  X ∈ Set.Icc p.d p.P ∧ Y ∈ Set.Icc p.d p.P ∧ X^2+Y^2 = p.P^2+p.d^2

lemma P_pos : 0 < p.P := p.hd.trans p.hdP
lemma Z_pos : 0 < p.Z := mul_pos p.hζ (sub_pos.mpr p.hdP)
lemma κ_gt : 1 < p.κ := p.hκ

@[simp] lemma y_zOf (Y : ℝ) : p.y (p.zOf Y) = Y := by
  unfold y zOf
  rw [mul_div_cancel_left₀ _ p.hζ.ne']
  ring

@[simp] lemma zOf_y (z : ℝ) : p.zOf (p.y z) = z := by
  unfold y zOf
  rw [add_sub_cancel_left,mul_div_cancel₀ _ p.hζ.ne']

lemma y_strict : StrictMono p.y :=
  fun _ _ h => add_lt_add_right (div_lt_div_of_pos_right h p.hζ) _

lemma zOf_mem {Y : ℝ} (hy : Y ∈ Set.Icc p.d p.P) :
    p.zOf Y ∈ Set.Icc 0 p.Z :=
  ⟨mul_nonneg p.hζ.le (sub_nonneg.mpr hy.1),
    mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 _) p.hζ.le⟩

lemma y_mem {z : ℝ} (hz : z ∈ Set.Icc 0 p.Z) : p.y z ∈ Set.Icc p.d p.P := by
  have he : p.y p.Z = p.P := p.y_zOf p.P
  exact ⟨le_add_of_nonneg_right (div_nonneg hz.1 p.hζ.le),
    (p.y_strict.monotone hz.2).trans_eq he⟩

lemma onArc {z : ℝ} (hz : z ∈ Set.Icc 0 p.Z) : p.OnArc (p.g z) (p.y z) := by
  obtain ⟨h₁,h₂⟩ := p.y_mem hz
  have hu := pow_le_pow_left₀ (p.hd.le.trans h₁) h₂ 2
  have hl := pow_le_pow_left₀ p.hd.le h₁ 2
  have hs : (p.g z)^2 = p.P^2+p.d^2-(p.y z)^2 :=
    sq_sqrt (by linarith only [hu,sq_nonneg p.d])
  have hg : 0 ≤ p.g z := sqrt_nonneg _
  refine ⟨⟨?_,?_⟩,⟨h₁,h₂⟩,by linarith⟩
  · nlinarith only [hs,hu,hg,p.hd]
  · nlinarith only [hs,hl,p.P_pos,hg]

lemma g_zOf {X Y : ℝ} (hxy : p.OnArc X Y) : p.g (p.zOf Y) = X := by
  unfold g
  rw [y_zOf,← hxy.2.2,add_sub_cancel_right,sqrt_sq (p.hd.le.trans hxy.1.1)]

lemma arc_iff (X Y : ℝ) :
    p.OnArc X Y ↔ ∃ z ∈ Set.Icc 0 p.Z, p.g z = X ∧ p.y z = Y := by
  constructor
  · intro hxy
    exact ⟨p.zOf Y,p.zOf_mem hxy.2.1,p.g_zOf hxy,p.y_zOf Y⟩
  · rintro ⟨z,hz,rfl,rfl⟩
    exact p.onArc hz

lemma g_strict : StrictAntiOn p.g (Set.Icc 0 p.Z) := by
  intro s hs t ht hst
  have h₁ := p.onArc hs
  have h₂ := p.onArc ht
  have hy := p.y_strict hst
  have hsq := pow_lt_pow_left₀ hy (p.hd.le.trans h₁.2.1.1) (show 2 ≠ (0:ℕ) by decide)
  by_contra! hbad
  linarith only [h₁.2.2,h₂.2.2,hsq,pow_le_pow_left₀ (p.hd.le.trans h₁.1.1) hbad 2]

lemma inBox {s t z : ℝ} (hs : s ∈ Set.Icc 0 p.Z)
    (hz : z ∈ Set.Icc 0 p.Z) :
    p.g z ≤ p.g s ∧ p.y z ≤ p.y t ↔ s ≤ z ∧ z ≤ t := by
  refine and_congr ?_ p.y_strict.le_iff_le
  constructor
  · intro h
    exact le_of_not_gt fun h' => (p.g_strict hz hs h').not_ge h
  · exact fun h => p.g_strict.antitoneOn hs hz h

lemma price {s : ℝ} (hs : s ≤ p.Z) (t : ℝ) :
    p.ξ*p.g s + p.ζ*p.y t - p.C₀ = t - p.h s := by
  rw [h,ite_eq_left hs,y,C₀,mul_add p.ζ,mul_div_cancel₀ _ p.hζ.ne']
  ring

@[simp] lemma g_zero : p.g 0 = p.P := by
  simp [g,y,sqrt_sq p.P_pos.le]
@[simp] lemma h_zero : p.h 0 = 0 := by
  simp [h,p.Z_pos.le]

/-- Continuous extension of the right secant slope to zero. -/
def secant (z : ℝ) := p.ξ*(p.y z+p.d)/(p.ζ*(p.P+p.g z))

lemma secant_zero : p.secant 0 = p.κ := by
  have := p.hζ
  have := p.P_pos
  simp only [secant,κ,g_zero,y,zero_div,add_zero]
  field_simp

lemma secant_cont : ContinuousAt p.secant 0 := by
  have hζ := p.hζ.ne'
  have hg : ContinuousAt p.g 0 := by unfold g y; fun_prop
  have hy : ContinuousAt p.y 0 := by unfold y; fun_prop
  unfold secant
  exact (continuousAt_const.mul (hy.add continuousAt_const)).div
    (continuousAt_const.mul (continuousAt_const.add hg))
    (mul_pos p.hζ (add_pos_of_pos_of_nonneg p.P_pos (sqrt_nonneg _))).ne'

lemma secant_identity {z : ℝ} (hz : z ∈ Set.Icc 0 p.Z) :
    p.h z = p.secant z*z := by
  have hh := (p.onArc hz).2.2
  have ht : 0 < p.ζ*(p.P+p.g z) :=
    mul_pos p.hζ (add_pos_of_pos_of_nonneg p.P_pos (sqrt_nonneg _))
  rw [h,ite_eq_left hz.2,secant,div_mul_eq_mul_div,eq_div_iff ht.ne']
  calc
    _ = p.ξ*p.ζ*(p.P^2-(p.g z)^2) := by ring
    _ = p.ξ*p.ζ*((p.y z)^2-p.d^2) := by
      rw [show p.P^2-(p.g z)^2 = (p.y z)^2-p.d^2 by linarith only [hh]]
    _ = p.ξ*(p.y z+p.d)*p.zOf (p.y z) := by unfold zOf; ring
    _ = _ := by rw [zOf_y]

lemma support {z : ℝ} (hz : 0 ≤ z) : p.κ*z ≤ p.h z := by
  by_cases ht : z ≤ p.Z
  · have hA := p.onArc ⟨hz,ht⟩
    rw [p.secant_identity ⟨hz,ht⟩]
    apply mul_le_mul_of_nonneg_right _ hz
    have hg := add_pos_of_pos_of_nonneg p.P_pos (show 0 ≤ p.g z from sqrt_nonneg _)
    rw [κ,secant,div_le_div_iff₀ (mul_pos p.hζ p.P_pos) (mul_pos p.hζ hg)]
    have hcmp : p.d*(p.P+p.g z) ≤ (p.y z+p.d)*p.P := by
      linarith only [mul_le_mul_of_nonneg_left hA.1.2 p.hd.le,
        mul_le_mul_of_nonneg_right hA.2.1.1 p.P_pos.le]
    linarith only [mul_le_mul_of_nonneg_left hcmp (mul_pos p.hξ p.hζ).le]
  · rw [h,ite_eq_right ht]

theorem slopes : Slopes p.Z (p.κ-1) p.h := by
  refine ⟨p.Z_pos,sub_pos.mpr p.κ_gt,?_,?_⟩
  · intro z hz
    rw [add_sub_cancel]
    exact p.support hz
  intro b hb
  have hs : p.secant 0 < 1+b := by rw [p.secant_zero]; linarith
  obtain ⟨r,hr,hbound⟩ := Metric.eventually_nhds_iff.mp
    (p.secant_cont.eventually (gt_mem_nhds hs))
  refine ⟨min p.Z (r/2),lt_min p.Z_pos (by positivity),min_le_left _ _,?_⟩
  intro z hz hu
  have h₁ := hu.trans (min_le_left _ _)
  have h₂ := hu.trans (min_le_right _ _)
  have hd : dist z 0 < r := by rw [Real.dist_eq,sub_zero,abs_of_nonneg hz]; linarith
  have hs' : p.secant z < 1+b := hbound hd
  rw [p.secant_identity ⟨hz,h₁⟩]
  exact mul_le_mul_of_nonneg_right hs'.le hz

theorem joint : Joint (countLog p.Z p.h) (entropy (p.κ-1)) :=
  endpointJoint p.slopes

#print axioms arc_iff
#print axioms inBox
#print axioms price
#print axioms slopes
#print axioms joint
end Physical
end ArcCost.Endpoint

