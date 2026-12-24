import Transport
import Gap
open OAI.LinearAlgebra.SpectralBooks SiteTensor Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1700000
open scoped Classical
variable {U F E H : Type} [Fintype U] [Nonempty U] [Field F] [Fintype E] [Fintype H]

def wt (d : E → ℕ) (e : E) : ℝ := Real.logb 2 (d e)
def wireTotal (d : E → ℕ) := ∑ e, wt d e
def cutVal (S : PortGraph U H) (b : H → ℕ) (f : U → Bool) : ℝ :=
  ∑ i, if f (S.tail i)=f (S.head i) then 0 else wt b i
def orient (u : ℂ) (j : Bool) := if j then u else -u
def drift (G : PortGraph U E) (p : U → ℂ) (d : E → ℕ) (f : U → Bool) :=
  ∑ i, (wt d i) • (orient (p (G.tail i)) (f (G.tail i)) +
    orient (p (G.head i)) (f (G.head i)))
def center (z : ℂ) (t : ℝ) (f : U → Bool) (i : U) := orient (t • z) (f i)

omit [Fintype E] in
lemma weight_pos {d : E → ℕ} (hd : ∀ i, 0 < d i) (i : E) : 0 ≤ wt d i :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast hd i)
lemma both {x : ℂ} (h : ‖x‖=1) : dist x (-x) = 2 := by
  rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ x,norm_smul,h]
  norm_num
lemma jump {x z : ℂ} (hx : ‖x‖=1) (hz : ‖z‖=1) (t : ℝ) (j : Bool) :
    dist x (orient (t • z) j) ≤ 1+t^2/2-t*⟪orient x j,z⟫ := by
  apply satellite
  cases j <;>
    simp [orient,dist_eq_norm,norm_sub_sq_real,norm_add_sq_real,Real.norm_eq_abs,sq_abs,hx,hz] <;> ring

omit [Fintype U] [Nonempty U] in
lemma centerLength (S : PortGraph U H) (b : H → ℕ) (f : U → Bool) {z : ℂ}
    (hz : ‖z‖=1) {t : ℝ} (ht : 0 ≤ t) :
    length S (center z t f) b = 2*t*cutVal S b f := by
  have norm : ‖t • z‖=t := by rw [norm_smul,hz,mul_one,Real.norm_eq_abs,abs_of_nonneg ht]
  have len : dist (t • z) (-(t • z))=2*t := by
    rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ (t • z),norm_smul,norm]; norm_num
  have rev := (dist_comm (-(t • z)) (t • z)).trans len
  unfold length cutVal
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  unfold center orient wt
  cases f (S.tail i) <;> cases f (S.head i) <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, dist_self,zero_mul,mul_zero,len,rev]

omit [Fintype U] [Nonempty U] in
lemma forwardBound (G : PortGraph U E) (d : E → ℕ) (hd : ∀ i, 0 < d i)
    (p : U → ℂ) (hp : ∀ u, ‖p u‖=1) (f : U → Bool) {z : ℂ} (hz : ‖z‖=1) (t : ℝ) :
    forwarding G p (center z t f) d ≤ (2+t^2)*wireTotal d - t*⟪drift G p d f,z⟫ := by
  unfold forwarding wireTotal drift
  rw [sum_inner,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [real_inner_smul_left,inner_add_left]
  unfold center wt
  have h := mul_le_mul_of_nonneg_right (add_le_add
    (jump (hp (G.tail i)) hz t (f (G.tail i)))
    (jump (hp (G.head i)) hz t (f (G.head i)))) (weight_pos hd i)
  unfold wt at h
  linarith only [h]

omit [Fintype U] [Nonempty U] in
theorem testCut (G : PortGraph U E) (d : E → ℕ) (hd : ∀ i, 0 < d i)
    (p : U → ℂ) (hp : ∀ u, ‖p u‖=1)
    (S : PortGraph U H) (b : H → ℕ)
    (f : U → Bool) {e : ℝ}
    (bound : ∀ q : U → ℂ, 2*wireTotal d ≤ length S q b + forwarding G p q d + e)
    {t : ℝ} (ht : 0 < t) :
    ‖drift G p d f‖ ≤ 2*cutVal S b f + t*wireTotal d+e/t := by
  let v := drift G p d f
  obtain ⟨z,hz,hzv⟩ : ∃ z : ℂ, ‖z‖=1 ∧ ⟪v,z⟫=‖v‖ := by
    by_cases g : v=0
    · exact ⟨1,by simp,by simp [g]⟩
    refine ⟨‖v‖⁻¹ • v,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr g)]
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have h := bound (center z t f)
  rw [centerLength _ _ _ hz ht.le] at h
  have u := forwardBound G d hd p hp f hz t
  unfold v at hzv
  rw [hzv] at u
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_div_cancel₀ _ ht.ne']
  linarith only [u,h]

theorem planewitness (F : Type) [Field F] (p : U → ℂ) (hp : ∀ u, ‖p u‖=1)
    (G : PortGraph U E) (S : PortGraph U H) (ha : ∀ i, p (G.head i) = -p (G.tail i)) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ Fintype.card U ∧ ∀ {J : Type} [Fintype J] [Nonempty J] (d : E → ℕ) (b : J → H → ℕ),
      (∀ i, 0 < d i) → (∀ j e, 0 < b j e) →
      (∃ Z : J → (∀ u, (net G F d).Leg u) → F, (net G F d).coeff = ∑ j, Z j ∧
        ∀ j, ofRaw { net G F d with coeff := Z j } ≤ ofRaw (net S F (b j))) →
      ∃ j, ∀ (f : U → Bool) (t : ℝ), 0 < t →
        ‖drift G p d f‖ ≤ 2*cutVal S (b j) f + t*wireTotal d +
          c*Real.logb 2 (Fintype.card J)/t := by
  obtain ⟨P,_⟩ := matrix_spectral_plane F
  let e := Complex.orthonormalBasisOneI.repr
  let R := P.pullback e e.isometry
  obtain ⟨c,hc,ce,h⟩ := transportConverse (E:=E) (H:=H) R p
  refine ⟨c,hc,?_,?_⟩
  · have l := R.transport (Raw.diagonal U F (Fin 2)) p (fun _ => 0)
    rw [R.collapsed,dist_zero_right] at l
    rw [ce]
    apply (le_abs_self _).trans
    simpa [Raw.diagonal,hp,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using l
  intro J _ _ d b hd hb hZ
  obtain ⟨j,hj⟩ := h G d S b hd hb hZ
  have eq : length G p d = 2*wireTotal d := by
    unfold length wireTotal wt
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [ha i,both (hp _)]
  simp only [eq] at hj
  exact ⟨j,fun f _ ht => testCut G d hd p hp S (b j) f hj ht⟩

#print axioms testCut
#print axioms planewitness
end ArcCost
end
