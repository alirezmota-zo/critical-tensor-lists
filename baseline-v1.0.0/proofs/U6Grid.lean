import EndpointMinimum

/-! A nested allocation, its price certificate and the geometric scale mesh.
No assumption on the interval response at arguments above Z is used. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
namespace U6
set_option maxHeartbeats 1800000

variable {m K : ℕ}

/-- Advance an existing allocation without decreasing any coordinate.
This is the successor operation of ArcCost.composition, retaining monotonicity. -/
lemma extendComp {z : Vec m} [NeZero m] (hz : ∀ i, 0 ≤ z i)
    {k₀ : Fin m → ℕ} {w₀ : ℝ} (sum₀ : ∑ i, k₀ i = K) (hw₀ : 0 ≤ w₀)
    (hit₀ : ∀ i, (k₀ i:ℝ)*w₀ ≤ z i ∧ z i ≤ ((k₀ i:ℝ)+1)*w₀)
    {n : ℕ} (hn : K ≤ n) :
    ∃ (k : Fin m → ℕ) (w : ℝ), ∑ i, k i = n ∧ 0 ≤ w ∧
      (∀ i, k₀ i ≤ k i) ∧ ∀ i, (k i:ℝ)*w ≤ z i ∧ z i ≤ ((k i:ℝ)+1)*w := by
  classical
  induction n, hn using Nat.le_induction with
  | base => exact ⟨k₀,w₀,sum₀,hw₀,fun _ => le_rfl,hit₀⟩
  | succ n _ ih =>
    obtain ⟨k,v,hk,_,hK,hw⟩ := ih
    obtain ⟨i,u,hu,he,hb⟩ := scale z hz k
    have uv : u ≤ v := le_of_mul_le_mul_left (he.ge.trans (hw i).2) (by positivity)
    let l (j : Fin m) := k j + if j=i then 1 else 0
    obtain ⟨a,w,h,ha,hub⟩ := scale z hz l
    have wu : w ≤ u := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (l a:ℝ)+1)
      rw [← ha]
      have kl : (k a:ℝ) ≤ l a := by exact_mod_cast (Nat.le_add_right (k a) (if a=i then 1 else 0))
      exact (hb a).trans (mul_le_mul_of_nonneg_right (by linarith only [kl]) hu)
    refine ⟨l,w,by simp [l,sum_add_distrib,hk],h,fun j => le_trans (hK j) (Nat.le_add_right _ _),fun j => ⟨?_,hub j⟩⟩
    by_cases hji : j=i
    · subst j
      simp only [l,↓reduceIte,Nat.cast_add,Nat.cast_one]
      exact (mul_le_mul_of_nonneg_left wu (by positivity)).trans he.ge
    · simp only [l,ite_eq_right hji,add_zero]
      exact (mul_le_mul_of_nonneg_left (wu.trans uv) (by positivity)).trans (hw j).1


lemma capShift {k l : Fin m → ℕ} {H A B : ℝ} (hh : 0 ≤ H)
    (hk : ∑ i, k i = K) (hl : ∑ i, l i = m+1) (hkl : ∀ i, k i ≤ l i)
    (hbad : ∑ i, (k i:ℝ)^2 ≤ A*m)
    (hmargin : H*((m:ℝ)+1-K) ≤ (B-A)*m) :
    ∑ i, min ((l i:ℝ)^2) H ≤ B*m := by
  have hk' : ∑ i, (k i:ℝ) = K := by exact_mod_cast hk
  have hl' : ∑ i, (l i:ℝ) = (m:ℝ)+1 := by exact_mod_cast hl
  calc
    _ ≤ ∑ i, ((k i:ℝ)^2 + H*((l i:ℝ)-k i)) := by
      apply sum_le_sum
      intro i _
      rcases (hkl i).eq_or_lt with h | h
      · rw [h,sub_self,mul_zero,add_zero]
        exact min_le_left _ _
      · have h' : (k i:ℝ)+1 ≤ l i := by exact_mod_cast h
        refine (min_le_right _ _).trans ?_
        linarith only [sq_nonneg (k i:ℝ),mul_le_mul_of_nonneg_left h' hh]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib,hk',hl']
      linarith only [hbad,hmargin]

def step (m : ℕ) : ℝ := 1/(2*(m:ℝ)+2)
def tiers (m : ℕ) : ℕ := ⌈5*log m / step m⌉₊ + 1

lemma step_pos (m : ℕ) : 0 < step m := by unfold step; positivity

lemma stepBound (hK : K ≤ m+1) :
    exp (step m) * ((K:ℝ)+m) ≤ (K:ℝ)+m+1 := by
  have h : (K:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hK
  have t : step m * ((K:ℝ)+m+1) ≤ 1 := by
    rw [step,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    linarith only [h]
  rw [mul_comm,← le_div_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg]
  linarith only [t,mul_le_mul_of_nonneg_left (add_one_le_exp (-step m))
    (by positivity : 0 ≤ (K:ℝ)+m+1)]

lemma tierBound (hm : 1 ≤ log m) (hm' : (1:ℝ) ≤ m) :
    (tiers m : ℝ) ≤ 22 * m * log m := by
  have hlog : 0 < log m := by linarith
  unfold tiers step
  push_cast
  have h := Nat.ceil_lt_add_one (show 0 ≤ 5*log m / (1/(2*(m:ℝ)+2)) by positivity)
  rw [div_div_eq_mul_div,div_one] at h ⊢
  linarith only [h,hm,mul_le_mul_of_nonneg_right hm' hlog.le]

lemma roundTier {w Z D : ℝ} (hm : (2:ℝ) ≤ m) (hZ : Z ≤ m)
    (hD : 1 ≤ D*m) (hw : 0 < w) (hz : w ≤ Z)
    (hl : D^2 ≤ ((m:ℝ)+2)*w) :
    ∃ j : Fin (tiers m), mesh Z (step m) j ≤ w ∧ w ≤ exp (step m)*mesh Z (step m) j := by
  have hm' : (0:ℝ) < m := by linarith
  have ha := step_pos m
  have hmw : 1 ≤ (m:ℝ)^4 * w := by
    have hb : (m:ℝ)+2 ≤ (m:ℝ)^2 := by nlinarith
    have ht : 1 ≤ (D*m)^2 := one_le_pow₀ hD
    rw [mul_pow,mul_comm (D^2)] at ht
    exact ht.trans <| (mul_le_mul_of_nonneg_left
      (hl.trans (mul_le_mul_of_nonneg_right hb hw.le)) (sq_nonneg _)).trans_eq (by ring)
  have ht : log Z - log w ≤ 5*log m := by
    have hp := log_nonneg hmw
    rw [log_mul (by positivity) hw.ne',log_pow] at hp
    push_cast at hp
    linarith only [hp,log_le_log (hw.trans_le hz) hZ]
  let v := (log Z-log w)/step m
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr (log_le_log hw hz)) ha.le
  have hv' : v ≤ 5*log m/step m := div_le_div_of_nonneg_right ht ha.le
  refine ⟨⟨⌈v⌉₊,Nat.lt_succ_of_le (Nat.ceil_mono hv')⟩,?_,?_⟩
  · rw [mesh,← le_log_iff_exp_le hw]
    linarith only [(div_le_iff₀ ha).mp (Nat.le_ceil v)]
  · rw [mesh,← exp_add,← log_le_iff_le_exp hw]
    have ht' := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hv) ha
    unfold v at ht'
    rw [add_mul,div_mul_cancel₀ _ ha.ne'] at ht'
    linarith

end U6
end ArcCost.Endpoint
