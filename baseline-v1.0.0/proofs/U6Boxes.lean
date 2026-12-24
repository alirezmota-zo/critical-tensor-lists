import U6Grid

/-! Finite critical cover. A trial box over budget is replaced by the origin.
Only boxes chosen by the allocation are required to pass the price test. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
namespace U6
set_option maxHeartbeats 1800000

variable {m K : ℕ} {Z c D A B H v : ℝ} {h : ℝ → ℝ}

lemma discard {L : Type} [Fintype L] (hh : 0 ≤ h 0)
    (lo hi : L → Vec m)
    (valid : ∀ j i, 0 ≤ lo j i ∧ lo j i ≤ hi j i)
    (select : ∀ z : Vec m, (∀ i, 0 ≤ z i ∧ z i ≤ Z) →
      ∃ j, ∑ i, (hi j i - h (lo j i)) ≤ (m:ℝ)*D^2 ∧
        ∀ i, lo j i ≤ z i ∧ z i ≤ hi j i) :
    Nonempty (Cover m L Z (D^2) h) := by
  classical
  let ok (j : L) := ∑ i, (hi j i - h (lo j i)) ≤ (m:ℝ)*D^2
  let b (u : L → Vec m) (j : L) : Vec m := if ok j then u j else fun _ => 0
  refine ⟨⟨b lo,b hi,?_,?_,?_⟩⟩
  · intro j i
    by_cases hj : ok j
    · simpa only [b,ite_eq_left hj] using valid j i
    · simp [b,hj]
  · intro j
    by_cases hj : ok j
    · simpa only [b,ite_eq_left hj] using (show ∑ i, (hi j i - h (lo j i)) ≤ (m:ℝ)*D^2 from hj)
    · simp only [b,ite_eq_right hj,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg D]) (Nat.cast_nonneg m)
  · intro z hz
    obtain ⟨j,hj,hzj⟩ := select z hz
    exact ⟨j,by simpa only [b,ite_eq_left (show ok j from hj)] using hzj⟩

def rare (m : ℕ) (H B : ℝ) := (comps m (m+1)).filter
  (fun f => ∑ i, min (((f i).val:ℝ)^2) H ≤ B*m)

abbrev Pick (m K : ℕ) (H B : ℝ) :=
  ↥(comps m K) ⊕ ↥(rare m H B)

def units : Pick m K H B → Fin m → ℕ
  | .inl f => fun i => (f.val i).val
  | .inr f => fun i => (f.val i).val

abbrev Boxes (m K : ℕ) (H B : ℝ) := Option (Fin (tiers m) × Pick m K H B)

lemma chooseComp [NeZero m] {z : Vec m} (hz : ∀ i, 0 ≤ z i)
    (hk : 0 < K) (hkm : K ≤ m+1)
    (hh : 0 ≤ H) (hmargin : H*((m:ℝ)+1-K) ≤ (B-A)*m) :
    ∃ (f : Pick m K H B) (w : ℝ),
      0 < ∑ i, units f i ∧ ∑ i, units f i ≤ m+1 ∧
      ((∑ i, units f i = K ∧ A*m ≤ ∑ i, (units f i:ℝ)^2) ∨
        ∑ i, units f i = m+1) ∧
      0 ≤ w ∧ ∀ i, (units f i:ℝ)*w ≤ z i ∧ z i ≤ ((units f i:ℝ)+1)*w := by
  obtain ⟨k,w,hs,hw,hz'⟩ := ArcCost.composition z hz K
  by_cases good : A*m ≤ ∑ i, (k i:ℝ)^2
  · have hki (i : Fin m) : k i ≤ K := hs ▸
      single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)
    let u : Fin m → Fin (K+1) := fun i => ⟨k i,Nat.lt_succ_of_le (hki i)⟩
    have hmem : u ∈ comps m K := mem_filter.mpr ⟨mem_univ _,hs⟩
    exact ⟨.inl ⟨u,hmem⟩,w,hs.symm ▸ hk,le_trans hs.le hkm,
      Or.inl ⟨hs,good⟩,hw,hz'⟩
  · obtain ⟨l,t,hl,ht,hkl,hz''⟩ := extendComp hz hs hw hz' hkm
    have hli (i : Fin m) : l i ≤ m+1 := hl ▸
      single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ i)
    let u : Fin m → Fin (m+1+1) := fun i => ⟨l i,Nat.lt_succ_of_le (hli i)⟩
    have hmem : u ∈ rare m H B := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,
      capShift hh hs hl hkl (le_of_not_ge good) hmargin⟩
    exact ⟨.inr ⟨u,hmem⟩,t,lt_of_lt_of_le (Nat.succ_pos m) hl.ge,hl.le,
      Or.inr hl,ht,hz''⟩

lemma price {k : Fin m → ℕ} {w : ℝ} (hc : 0 < c) (hv : v^2 = c*A)
    (support : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s)
    (hw : 0 ≤ w) (inside : ∀ i, (k i:ℝ)*w ≤ Z)
    (hkm : ∑ i, k i ≤ m+1)
    (choice : ((∑ i, k i = K ∧ A*m ≤ ∑ i, (k i:ℝ)^2) ∨ ∑ i, k i = m+1))
    (hdef : (m:ℝ)+1-K ≤ 2*v*D*m) :
    ∑ i, (exp (step m)*((k i:ℝ)+1)*w - h ((k i:ℝ)*w)) ≤ (m:ℝ)*D^2 := by
  let n := ∑ i, k i
  have hn : ∑ i, (k i:ℝ) = n := by exact_mod_cast (rfl : ∑ i, k i = n)
  have ht := stepBound hkm
  have hs : exp (step m)*((n:ℝ)+m)*w ≤ ((n:ℝ)+m+1)*w :=
    mul_le_mul_of_nonneg_right ht hw
  calc
    _ ≤ ∑ i, (exp (step m)*((k i:ℝ)+1)*w -
        (2*((k i:ℝ)*w)+c*((k i:ℝ)*w)^2)) := by
      exact sum_le_sum fun i _ => sub_le_sub_left
        (support _ (by positivity) (inside i)) _
    _ = exp (step m)*((n:ℝ)+m)*w -
        (2*((n:ℝ)*w)+c*((∑ i, (k i:ℝ)^2)*w^2)) := by
      simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,mul_pow,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hn]
    _ ≤ _ := by
      rcases choice with ⟨he,hge⟩ | he
      · have hdef' : (m:ℝ)+1-n ≤ 2*v*D*m := by
          rw [show n = K from he]
          exact hdef
        have hp : v^2*(m:ℝ)*w^2 ≤ c*(∑ i, (k i:ℝ)^2)*w^2 := by
          rw [hv,mul_assoc c]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge hc.le) (sq_nonneg _)
        have hs' : 0 ≤ (m:ℝ)*(D-v*w)^2 := by positivity
        linarith only [hs,hs',hp,mul_le_mul_of_nonneg_right hdef' hw]
      · have he' : (n:ℝ) = (m:ℝ)+1 := by exact_mod_cast (show n = m+1 from he)
        have sq : 0 ≤ ∑ i, (k i:ℝ)^2 := sum_nonneg fun _ _ => sq_nonneg _
        linarith only [hs,congrArg (fun x : ℝ => x*w) he',
          (show 0 ≤ c*((∑ i, (k i:ℝ)^2)*w^2) by positivity),
          (show 0 ≤ (m:ℝ)*D^2 by positivity)]


theorem meshCover
    (hm : (2:ℝ) ≤ m) (hz : 0 < Z) (hZ : Z ≤ m)
    (hc : 0 < c) (hv : v^2 = c*A)
    (support : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s)
    (hD : 1 ≤ D*m) (hk : 0 < K) (hkm : K ≤ m+1)
    (hh : 0 ≤ H) (hmargin : H*((m:ℝ)+1-K) ≤ (B-A)*m)
    (hdef : (m:ℝ)+1-K ≤ 2*v*D*m) :
    Nonempty (Cover m (Boxes m K H B) Z (D^2) h) := by
  classical
  have hm' : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have : NeZero m := ⟨hm'.ne'⟩
  let lo : Boxes m K H B → Vec m
    | none => fun _ => 0
    | some (j,f) => fun i => (units f i:ℝ) * mesh Z (step m) j
  let hi : Boxes m K H B → Vec m
    | none => fun _ => D^2
    | some (j,f) => fun i => exp (step m) * ((units f i:ℝ)+1)* mesh Z (step m) j
  have hzero : 0 ≤ h 0 := by simpa using support 0 le_rfl hz.le
  refine discard hzero lo hi ?_ ?_
  · rintro (_|⟨j,f⟩) i
    · exact ⟨le_rfl,sq_nonneg _⟩
    · simp only [lo,hi]
      have he : 1 ≤ exp (step m) := one_le_exp_iff.mpr (step_pos m).le
      refine ⟨mul_nonneg (by positivity) (exp_pos _).le,
        mul_le_mul_of_nonneg_right ?_ (exp_pos _).le⟩
      exact (le_add_of_nonneg_right zero_le_one).trans
        (le_mul_of_one_le_left (by positivity) he)
  · intro z hzz
    by_cases small : ∀ i, z i ≤ D^2
    · refine ⟨none,?_,fun i => ⟨(hzz i).1,small i⟩⟩
      simp only [hi,lo,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hzero) (Nat.cast_nonneg m)
    push Not at small
    obtain ⟨i,hbig⟩ := small
    obtain ⟨f,w,hp,hk',choice,hw,hit⟩ :=
      chooseComp (fun i => (hzz i).1) hk hkm hh hmargin
    let k := units f
    have hki (j : Fin m) : k j ≤ m+1 :=
      le_trans (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ j)) hk'
    have hl : D^2 ≤ ((m:ℝ)+2)*w := by
      have hsmall : (k i:ℝ)+1 ≤ (m:ℝ)+2 := by
        have h : (k i:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hki i
        linarith
      exact hbig.le.trans ((hit i).2.trans (mul_le_mul_of_nonneg_right hsmall hw))
    have hwp : 0 < w := pos_of_mul_pos_right
      ((sq_pos_of_pos (pos_of_mul_pos_left (zero_lt_one.trans_le hD) (Nat.cast_nonneg _))).trans_le hl)
      (by positivity)
    have hu : w ≤ Z := by
      by_contra! hbad
      have hall : ∀ j, units f j = 0 := by
        intro j
        by_contra hx
        have hh' : (1:ℝ) ≤ units f j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
        exact (not_le.mpr hbad) ((le_mul_of_one_le_left hw hh').trans
          ((hit j).1.trans (hzz j).2))
      simp [hall] at hp
    obtain ⟨j,hj,hj'⟩ := roundTier hm hZ hD hwp hu hl
    have low (l : Fin m) : (k l:ℝ) * mesh Z (step m) j ≤ z l :=
      (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (k l))).trans (hit l).1
    refine ⟨some (j,f),price hc hv support (exp_pos _).le
      (fun l => (low l).trans (hzz l).2) hk' choice hdef,
      fun l => ⟨low l,(hit l).2.trans ?_⟩⟩
    change ((k l:ℝ)+1)*w ≤ exp (step m)*((k l:ℝ)+1)*mesh Z (step m) j
    rw [mul_comm (exp (step m)),mul_assoc]
    exact mul_le_mul_of_nonneg_left hj' (by positivity)

theorem coverSize (hz : 0 < Z)
    (cov : Nonempty (Cover m (Boxes m K H B) Z (D^2) h)) :
    countLog Z h m (D^2) ≤ log ((tiers m:ℝ)*
        (((comps m K).card:ℝ) + ((rare m H B).card:ℝ)) + 1) := by
  classical
  let L := Boxes m K H B
  have hs : Fintype.card L ∈ sizes Z h m (D^2) := ⟨L,inferInstance,cov,rfl⟩
  have hp : 0 < sInf (sizes Z h m (D^2)) := by
    obtain ⟨T,inst,⟨C⟩,he⟩ := Nat.sInf_mem (Set.nonempty_of_mem hs)
    obtain ⟨j,_⟩ := C.covers (fun _ => 0) (fun _ => ⟨le_rfl,hz.le⟩)
    rw [he]
    exact Fintype.card_pos_iff.mpr ⟨j⟩
  unfold countLog
  apply log_le_log (by exact_mod_cast hp)
  have hcmp := Nat.sInf_le hs
  simp only [L,Boxes,Pick,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_sum,Fintype.card_coe] at hcmp
  exact_mod_cast hcmp

#print axioms meshCover
#print axioms coverSize
end U6
end ArcCost.Endpoint
