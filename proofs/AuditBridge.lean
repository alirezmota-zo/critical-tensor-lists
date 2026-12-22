import Theorem6
open ArcCost ArcCost.Endpoint Real Filter Finset
noncomputable section
namespace R6Audit
set_option maxHeartbeats 2400000

/-- Same budgets and same labels, with both endpoints bounded. -/
def boundedSizes (Z : ℝ) (h : ℝ → ℝ) (m : ℕ) (δ : ℝ) : Set ℕ :=
  {k | ∃ (L : Type) (_ : Fintype L) (C : Cover m L Z δ h),
    (∀ j i, C.hi j i ≤ Z) ∧ k = Fintype.card L}

theorem clipSizes {Z δ : ℝ} (hZ : 0 ≤ Z) (h : ℝ → ℝ) (m : ℕ) :
    boundedSizes Z h m δ = sizes Z h m δ := by
  classical
  ext k
  constructor
  · rintro ⟨L, inst, C, _, e⟩
    exact ⟨L,inst,⟨C⟩,e⟩
  rintro ⟨L, inst, ⟨C⟩, e⟩
  obtain ⟨l₀, h₀⟩ := C.covers (fun _ => 0) (fun _ => ⟨le_rfl,hZ⟩)
  let f := fun l => if ∀ i, C.lo l i ≤ Z then l else l₀
  have good (l : L) (i : Fin m) : C.lo (f l) i ≤ Z := by
    unfold f
    split
    · next h' => exact h' i
    · exact (h₀ i).1.trans hZ
  refine ⟨L,inst,⟨C.lo ∘ f,fun l i => min (C.hi (f l) i) Z,?_,?_,?_⟩,?_,e⟩
  · exact fun l i => ⟨(C.valid (f l) i).1,le_min (C.valid (f l) i).2 (good l i)⟩
  · intro l
    apply le_trans _ (C.cost (f l))
    exact sum_le_sum fun i _ => sub_le_sub (min_le_left _ _) le_rfl
  · intro z hz
    obtain ⟨l,hl⟩ := C.covers z hz
    have hfl : f l = l := ite_eq_left fun i => (hl i).1.trans (hz i).2
    refine ⟨l,fun i => ?_⟩
    simp only [Function.comp_apply,hfl]
    exact ⟨(hl i).1,le_min (hl i).2 (hz i).2⟩
  · exact fun l i => min_le_right _ _

theorem rawTensorCount (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) :
    ∃ t R : ℝ, 0 < t ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^3 ≤ t*m →
      ∀ (F : Type) [Field F] (U : Type) [Fintype U] [Nontrivial U]
        (A B C D : Fin m → U), SquareTree A B C D →
      |log (↑(sInf (p.tensorSizes F A B C D a b ((x/m)^2))) : ℝ) -
        center6 m + (1/2)*log x + rate6 p.c6*x| ≤ R := by
  obtain ⟨t,R,ht,u⟩ := p.precise6 hk
  refine ⟨t,R,ht,?_⟩
  filter_upwards [u,eventually_gt_atTop 0] with m hm mp
  intro x hx hx' F f U fu nu A B C D tree
  rw [p.tensorSizes_eq F H mp tree (sq_nonneg _)]
  exact hm x hx hx'

#print axioms clipSizes
#print axioms rawTensorCount
end R6Audit
end
-- R6 proof of exactScalar6 with the witness exposed at the interface.
open ArcCost.Endpoint Real Filter
noncomputable section
namespace R6Audit
set_option maxHeartbeats 1800000
theorem printedScalar {h : ℝ → ℝ} {c D Z : ℝ} (hc : 0 < c) (hd : 0 < D)
    (hz : 0 < Z) (hh : ∀ s ∈ Set.Icc 0 Z, h s ≤ 2*s+c*s^2+D*s^3) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ q in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      tail6 c q s - tail6 c q t ≤
      (1/4)*exp (q*(t-h s)+β/q^2 - (1/64)*min 1 ((q*(t-s)-log 2)^2)) := by
  obtain ⟨β,hb,cost⟩ := sharpSurplus6 hc hd
  refine ⟨β,hb,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1/(c*Z^2))] with q hq a
  have stop : 1 ≤ c*q*Z^2 := by
    rw [div_le_iff₀ (by positivity)] at a
    linarith only [a]
  intro s t hs hst
  by_cases zero : 1-c/q*poly6 (q*s) ≤ 0
  · have z : tail6 c q s = 0 := by rw [tail6,max_eq_left zero,mul_zero]
    rw [z]
    exact le_trans (sub_nonpos.mpr (tail6_nonneg c q t)) (by positivity)
  have pos := lt_of_not_ge zero
  have small : s ≤ Z := by
    by_contra! hZ
    have h1 : tail6 c q s ≤ tail6 c q Z := tail6_anti hc hq hz.le hs hZ.le
    rw [tail6_stop hc hq hz stop,tail6,max_eq_right pos.le] at h1
    exact (not_lt_of_ge h1) (mul_pos (exp_pos _) pos)
  have qs : c*(q*s)^2 ≤ q := by
    have ln : 0 ≤ log 2 := log_nonneg (by norm_num)
    have g : (q*s)^2 ≤ poly6 (q*s) := by
      unfold poly6
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    have lead : c/q*poly6 (q*s) < 1 := by linarith only [pos]
    rw [div_mul_eq_mul_div,div_lt_iff₀ hq,one_mul] at lead
    exact le_trans (mul_le_mul_of_nonneg_left g hc.le) lead.le
  let T := q*(t-s)
  have ht : 0 ≤ T := mul_nonneg hq.le (sub_nonneg.mpr hst)
  have et : exp (-q*t) = exp (-q*s)*exp (-T) := by
    rw [← exp_add]
    congr 1
    unfold T
    ring
  have id : 1/4*exp (T-q*s)*(4*exp (-T)) = exp (-q*s) := by
    rw [show 1/4*exp (T-q*s)*(4*exp (-T)) = exp (T-q*s)*exp (-T) by ring,← exp_add]
    congr 1
    ring
  calc
    _ ≤ exp (-q*s)*((1-c/q*poly6 (q*s)) - exp (-T)*(1-c/q*poly6 (q*s+T))) := by
      rw [tail6,max_eq_right pos.le,tail6,et,show q*s+T = q*t by unfold T; ring,
        mul_sub (exp (-q*s)) (1-c/q*poly6 (q*s)),← mul_assoc (exp (-q*s)) (exp (-T))]
      apply sub_le_sub_left
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    _ = 1/4*exp (T-q*s)*(4*exp (-T)*
        ((1-c/q*poly6 (q*s)) - exp (-T)*(1-c/q*poly6 (q*s+T)))) := by
      rw [← mul_assoc,id]
    _ ≤ 1/4*exp (T-q*s)*exp (-(c*(q*s)^2/q)-D*(q*s)^3/q^2+β/q^2-(1/64)*min 1 ((T-log 2)^2)) :=
      mul_le_mul_of_nonneg_left
        (sharpRaw6 hc hd hb (cost _ (mul_nonneg hq.le hs)) hq qs (mul_nonneg hq.le hs) ht) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc,← exp_add]
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
      unfold T
      rw [show c*(q*s)^2/q = c*q*s^2 by field_simp,
        show D*(q*s)^3/q^2 = D*q*s^3 by field_simp]
      linarith only [mul_le_mul_of_nonneg_left (hh s ⟨hs,small⟩) hq.le]

#print axioms printedScalar
end R6Audit
end

