import EndpointMass

/-! Multiscale packing for an actual finite product cover. -/
open MeasureTheory Real Finset
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1200000
variable {m : ℕ} {L : Type} [Fintype L] {Z δ a B : ℝ} {h : ℝ → ℝ}

structure Cover (m : ℕ) (L : Type) (Z δ : ℝ) (h : ℝ → ℝ) where
  lo : L → Vec m
  hi : L → Vec m
  valid : ∀ j i, 0 ≤ lo j i ∧ lo j i ≤ hi j i
  cost : ∀ j, ∑ i, (hi j i - h (lo j i)) ≤ (m:ℝ)*δ
  covers : ∀ z : Vec m, (∀ i, 0 ≤ z i ∧ z i ≤ Z) →
    ∃ j, ∀ i, lo j i ≤ z i ∧ z i ≤ hi j i

def hits (C : Cover m L Z δ h) (a B q : ℝ) (j : L) :=
  ∃ x ∈ shell m B, ∀ i,
    C.lo j i ≤ pull (a*q) x i ∧ pull (a*q) x i ≤ C.hi j i

def active (C : Cover m L Z δ h) (a B q : ℝ) : Finset L := by
  classical
  exact univ.filter (hits C a B q)

lemma mem_active {C : Cover m L Z δ h} {q : ℝ} {j : L} :
    j ∈ active C a B q ↔ hits C a B q j := by
  classical
  simp [active]

omit [Fintype L] in
lemma linearCost {C : Cover m L Z δ h} {q Z₀ : ℝ} {j : L}
    (ha : 0 < a) (hq : 0 < q) (hz : B/(a*q) ≤ Z₀)
    (hh : ∀ s, 0 ≤ s → s ≤ Z₀ → h s ≤ (1+a)*s)
    (hj : hits C a B q j) :
    ∑ i, (C.hi j i - (1+a)*C.lo j i) ≤ m*δ := by
  obtain ⟨x,hx,hin⟩ := hj
  refine le_trans (sum_le_sum fun i _ => sub_le_sub_left
    (hh _ (C.valid j i).1 ((hin i).1.trans
      (((pull_mem (mul_pos ha hq) hx).1 i).2.trans hz))) _) (C.cost j)

theorem oneScale (C : Cover m L Z δ h) {q Z₀ : ℝ} (hB : 0 ≤ B)
    (ha : 0 < a) (hq : 0 < q) (hz : B/(a*q) ≤ Z₀) (hz' : Z₀ ≤ Z)
    (hh : ∀ s, 0 ≤ s → s ≤ Z₀ → h s ≤ (1+a)*s) :
    (1-exp (-B))^m - (exp (1/2)/2)^m ≤
      ((active C a B q).card : ℝ) * exp ((m:ℝ)*(q*δ-entropy a)) := by
  classical
  let R j := Set.Icc (push (a*q) (C.hi j)) (push (a*q) (C.lo j))
  have hc : shell m B ⊆ ⋃ j ∈ active C a B q, R j := by
    intro x hx
    have hp := (pull_mem (mul_pos ha hq) hx).1
    obtain ⟨j,hj⟩ := C.covers (pull (a*q) x)
      (fun i => ⟨(hp i).1,(hp i).2.trans (hz.trans hz')⟩)
    exact Set.mem_biUnion (mem_active.mpr ⟨x,hx,hj⟩) (push_mem (mul_pos ha hq) hx hj)
  have hk : IsCompact (⋃ j ∈ active C a B q, R j) :=
    (active C a B q).finite_toSet.isCompact_biUnion (fun _ _ => isCompact_Icc)
  refine (shellMass hB).trans ((measureReal_mono hc hk.measure_lt_top.ne).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_))
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun j hj =>
    rectMass ha hq (fun i => (C.valid j i).2) (linearCost ha hq hz hh (mem_active.mp hj)))

omit [Fintype L] in
lemma distinctScale {C : Cover m L Z δ h} {p q Z₀ : ℝ} {j : L}
    (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hz : B/(a*q) ≤ Z₀)
    (hh : ∀ s, 0 ≤ s → s ≤ Z₀ → h s ≤ (1+a)*s)
    (sep : (m:ℝ)*δ + (1+a)*(m*(B/(a*q))) < (m:ℝ)/2/(a*p))
    (hi : hits C a B p j) (hj : hits C a B q j) : False := by
  have hcost := linearCost ha hq hz hh hj
  obtain ⟨x,hx,hix⟩ := hi
  obtain ⟨y,hy,hiy⟩ := hj
  have hl : (m:ℝ)/2/(a*p) ≤ ∑ i, C.hi j i := by
    apply (div_le_iff₀' (mul_pos ha hp)).mpr
    exact (pull_mem (mul_pos ha hp) hx).2.trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hix i).2) (mul_pos ha hp).le)
  have hu : ∑ i, C.lo j i ≤ m * (B/(a*q)) := by
    simpa using (sum_le_sum (s := univ) fun i _ =>
      (hiy i).1.trans (((pull_mem (mul_pos ha hq) hy).1 i).2))
  rw [sum_sub_distrib,← mul_sum] at hcost
  linarith only [hl,sep,hcost,mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+a by positivity)]

theorem packing (C : Cover m L Z δ h) {Z₀ ε : ℝ}
    (Q : Finset ℝ) (hB : 0 ≤ B) (ha : 0 < a) (hz : Z₀ ≤ Z)
    (hh : ∀ s, 0 ≤ s → s ≤ Z₀ → h s ≤ (1+a)*s)
    (hq : ∀ q ∈ Q, 0 < q ∧ B/(a*q) ≤ Z₀ ∧ q*δ ≤ ε)
    (sep : ∀ p ∈ Q, ∀ q ∈ Q, p < q →
      (m:ℝ)*δ + (1+a)*(m*(B/(a*q))) < (m:ℝ)/2/(a*p)) :
    (Q.card:ℝ)*((1-exp (-B))^m - (exp (1/2)/2)^m) ≤
      (Fintype.card L : ℝ)*exp ((m:ℝ)*(ε-entropy a)) := by
  classical
  have hd : (Q : Set ℝ).PairwiseDisjoint (active C a B) := by
    intro p hp q hq' hpq
    refine disjoint_left.mpr fun j hi hj => ?_
    rcases lt_or_gt_of_ne hpq with h|h
    · exact distinctScale ha (hq p hp).1 (hq q hq').1 (hq q hq').2.1 hh
        (sep p hp q hq' h) (mem_active.mp hi) (mem_active.mp hj)
    · exact distinctScale ha (hq q hq').1 (hq p hp).1 (hq p hp).2.1 hh
        (sep q hq' p hp h) (mem_active.mp hj) (mem_active.mp hi)
  calc
    _ = ∑ _ ∈ Q, ((1-exp (-B))^m - (exp (1/2)/2)^m) := by simp [mul_sub]
    _ ≤ ∑ q ∈ Q, ((active C a B q).card:ℝ)*exp ((m:ℝ)*(ε-entropy a)) := by
      apply sum_le_sum
      intro q h
      refine (oneScale C hB ha (hq q h).1 (hq q h).2.1 hz hh).trans ?_
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (hq q h).2.2 _) (by positivity)))
        (by positivity)
    _ ≤ _ := by
      rw [← sum_mul,← Nat.cast_sum,← card_biUnion hd]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) (exp_pos _).le

open Filter Topology

/-- For each prescribed entropy loss a fixed truncated shell retains
at least the requested exponential mass in all sufficiently large dimensions. -/
theorem concentrated {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      exp ((n:ℝ)*(-η)) ≤ (1-exp (-B))^n - (exp (1/2)/2)^n := by
  have half : exp (1/2) / 2 < 1 := by
    have he : exp (1/2)*exp (1/2) < 4 := by
      rw [← exp_add,show (1:ℝ)/2+1/2 = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    nlinarith
  have hc : max (exp (-η)) (exp (1/2)/2) < 1 :=
    max_lt (exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)) half
  obtain ⟨B,hB,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (sub_pos.mpr hc))).exists
  have hlim : max (exp (-η)) (exp (1/2)/2) < 1-exp (-B) := by
    change exp (-B) < _ at he
    linarith
  have h₁ := (max_lt_iff.mp hlim).1
  have h₂ := (max_lt_iff.mp hlim).2
  have h₃ := (exp_pos _).trans h₁
  have hpow {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1-exp (-B)) :
      ∀ᶠ n : ℕ in atTop, x^n < 1/2 * (1-exp (-B))^n := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hx h₃.le) ((div_lt_one h₃).mpr hx')
    filter_upwards [h.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with n hn
    rw [div_pow] at hn
    exact (div_lt_iff₀ (pow_pos h₃ n)).mp hn
  refine ⟨B,hB,?_⟩
  filter_upwards [hpow (exp_pos _).le h₁,hpow (by positivity) h₂] with n hn hk
  rw [exp_nat_mul]
  linarith

#print axioms concentrated
#print axioms packing
end ArcCost.Endpoint

