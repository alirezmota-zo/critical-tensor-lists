import EndpointPacking
import EndpointPhase

/-! A finite upper cover. Its composition count follows from an elementary
geometric generating function, without asymptotic factorial estimates. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1600000

def comps (m K : ℕ) :=
  (univ : Finset (Fin m → Fin (K+1))).filter (fun f => ∑ i, (f i).val = K)

lemma compWeight {m K : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ((comps m K).card : ℝ) * p^K ≤ (1/(1-p))^m := by
  let w (_ : Fin m) (j : Fin (K+1)) := p^j.val
  have hw (i : Fin m) : ∑ j, w i j ≤ 1/(1-p) := by
    unfold w
    rw [Fin.sum_univ_eq_sum_range (fun j => p^j)]
    apply (le_div_iff₀ (by linarith : 0 < 1-p)).mpr
    linarith [geom_sum_mul p (K+1),pow_pos hp (K+1)]
  calc
    _ = ∑ f ∈ comps m K, ∏ i, w i (f i) := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro f hf
      unfold w
      rw [prod_pow_eq_pow_sum,(mem_filter.mp hf).2]
    _ ≤ ∑ f : Fin m → Fin (K+1), ∏ i, w i (f i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        prod_nonneg fun _ _ => (pow_pos hp _).le)
    _ = ∏ i, ∑ j, w i j := (Fintype.prod_sum w).symm
    _ ≤ ∏ _ : Fin m, 1/(1-p) := prod_le_prod₀
      (fun _ _ => sum_nonneg fun _ _ => (pow_pos hp _).le) (fun i _ => hw i)
    _ = _ := by simp

lemma compCount {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ((comps m ⌈(m:ℝ)/a⌉₊).card : ℝ) ≤ exp ((m:ℝ)*entropy a + log (1+a)) := by
  let p := (1+a)⁻¹
  let K := ⌈(m:ℝ)/a⌉₊
  have hp : 0 < p := by unfold p; positivity
  have hq : p < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have he : 1/(1-p) = exp (log (1+a)-log a) := by
    rw [exp_sub,exp_log (by positivity),exp_log ha]
    have hh : 1-p=a/(1+a) := by
      unfold p
      field_simp
      ring
    rw [hh,one_div,inv_div]
  have hw := compWeight (m:=m) (K:=K) hp hq
  rw [he,← exp_nat_mul] at hw
  have ht : p^K = exp ((K:ℝ)*(-log (1+a))) := by
    rw [exp_nat_mul,exp_neg,exp_log (by positivity)]
  rw [ht] at hw
  refine le_of_mul_le_mul_right (hw.trans ?_) (exp_pos _)
  rw [← exp_add,exp_le_exp]
  have hk : (K:ℝ) ≤ m/a+1 := (Nat.ceil_lt_add_one (by positivity)).le
  unfold entropy
  have hh := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ log (1+a) from log_nonneg (by linarith))
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

def scales (Z A x : ℝ) (K : ℕ) := ⌈(|log Z|+K+exp x)/A⌉₊+1
def mesh (Z A : ℝ) (j : ℕ) := exp (log Z - A*j)

lemma roundScale {w Z A x : ℝ} {K : ℕ} (hw : 0 < w) (hz : w ≤ Z)
    (hl : cap x ≤ ((K:ℝ)+1)*w) (ha : 0 < A) :
    ∃ j : Fin (scales Z A x K), mesh Z A j ≤ w ∧ w ≤ exp A * mesh Z A j := by
  have h := log_le_log (show 0 < cap x from exp_pos _) hl
  rw [cap,log_exp,log_mul (by positivity) hw.ne'] at h
  let v := (log Z-log w)/A
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr (log_le_log hw hz)) ha.le
  have hv' : v ≤ (|log Z|+K+exp x)/A := by
    apply div_le_div_of_nonneg_right _ ha.le
    linarith [le_abs_self (log Z),log_le_sub_one_of_pos (show (0:ℝ)<K+1 by positivity)]
  refine ⟨⟨⌈v⌉₊,Nat.lt_succ_of_le (Nat.ceil_mono hv')⟩,?_,?_⟩
  · rw [mesh,← le_log_iff_exp_le hw]
    linarith only [(div_le_iff₀ ha).mp (Nat.le_ceil v)]
  · rw [mesh,← exp_add,← log_le_iff_le_exp hw]
    have ht := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hv) ha
    unfold v at ht
    rw [add_mul,div_mul_cancel₀ _ ha.ne'] at ht
    linarith

abbrev Index (m K : ℕ) (Z A x : ℝ) :=
  Option (Fin (scales Z A x K) × ↥(comps m K))

lemma upperCover {m K : ℕ} {Z A x c : ℝ} {h : ℝ → ℝ}
    (hm : 0 < m) (hk : 0 < K) (ha : 0 < A)
    (hh : ∀ s, 0 ≤ s → c*s ≤ h s)
    (hc : exp A*((K:ℝ)+m) ≤ c*K) :
    Nonempty (Cover m (Index m K Z A x) Z (cap x) h) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let lo : Index m K Z A x → Vec m
    | none => fun _ => 0
    | some (j,k) => fun i => ((k.val i).val:ℝ) * mesh Z A j
  let hi : Index m K Z A x → Vec m
    | none => fun _ => cap x
    | some (j,k) => fun i => exp A * (((k.val i).val:ℝ)+1)* mesh Z A j
  refine ⟨⟨lo,hi,?_,?_,?_⟩⟩
  · rintro (_|⟨j,k⟩) i
    · exact ⟨le_rfl,(exp_pos _).le⟩
    · simp only [lo,hi]
      have he : 1 ≤ exp A := one_le_exp_iff.mpr ha.le
      refine ⟨mul_nonneg (by positivity) (exp_pos _).le,
        mul_le_mul_of_nonneg_right ?_ (exp_pos _).le⟩
      exact (le_add_of_nonneg_right zero_le_one).trans
        (le_mul_of_one_le_left (by positivity) he)
  · rintro (_|⟨j,k⟩)
    · have he := hh 0 le_rfl
      simp only [hi,lo,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    · have he : ∑ i, ((k.val i).val:ℝ) = K := by exact_mod_cast (mem_filter.mp k.property).2
      have hg := ArcCost.gridCost (fun i => (k.val i).val) (w := mesh Z A j)
        (r := exp A) (c := c) (exp_pos _).le (by rw [he,Fintype.card_fin]; exact hc)
      refine (sum_le_sum ?_).trans (hg.trans (mul_nonneg (by positivity) (exp_pos _).le))
      intro i _
      exact sub_le_sub_left (hh _ (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)) _
  · intro z hz
    by_cases hsmall : ∀ i, z i ≤ cap x
    · exact ⟨none,fun i => ⟨(hz i).1,hsmall i⟩⟩
    push Not at hsmall
    obtain ⟨i,hi⟩ := hsmall
    obtain ⟨k,w,hk',hw,hbounds⟩ := ArcCost.composition z (fun i => (hz i).1) K
    have hki (j : Fin m) : k j ≤ K := hk' ▸
      single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have hl : cap x ≤ ((K:ℝ)+1)*w := hi.le.trans ((hbounds i).2.trans
      (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr (hki i)) _) hw))
    have hp : 0 < w := pos_of_mul_pos_right ((show 0 < cap x from exp_pos _).trans_le hl)
      (by positivity)
    have hu : w ≤ Z := by
      by_contra! hbad
      have hall : ∀ j, k j = 0 := by
        intro j
        by_contra hx
        have hh : (1:ℝ) ≤ k j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
        exact (not_le.mpr hbad) ((le_mul_of_one_le_left hw hh).trans
          ((hbounds j).1.trans (hz j).2))
      simp [hall] at hk'
      omega
    obtain ⟨j,hj,hj'⟩ := roundScale hp hu hl ha
    let u : Fin m → Fin (K+1) := fun i => ⟨k i,Nat.lt_succ_of_le (hki i)⟩
    have hmem : u ∈ comps m K := mem_filter.mpr ⟨mem_univ _, hk'⟩
    refine ⟨some (j,⟨u,hmem⟩),fun l => ⟨(mul_le_mul_of_nonneg_left hj
      (Nat.cast_nonneg (k l))).trans (hbounds l).1,(hbounds l).2.trans ?_⟩⟩
    change ((k l:ℝ)+1)*w ≤ exp A*((k l:ℝ)+1)*mesh Z A j
    rw [mul_comm (exp A),mul_assoc]
    exact mul_le_mul_of_nonneg_left hj' (by positivity)

#print axioms compCount
#print axioms upperCover
end ArcCost.Endpoint

