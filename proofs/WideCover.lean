import WideDefs

/-! A one-step crossing certificate for adaptive allocations, with a separate
scale net for each admissible allocation. The number of possible predecessors
does not enter the size of the resulting cover. -/
open Real Finset
noncomputable section
namespace ArcCost.Endpoint.Wide
set_option maxHeartbeats 2000000

variable {m K : ℕ} {Z c M x : ℝ} {h : ℝ → ℝ}

private lemma score_nonneg (k : Fin m → ℕ) : 0 ≤ Q k :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- One monotone step adds at most one to the Euclidean length. -/
private lemma score_step {k l : Fin m → ℕ}
    (hk : ∑ i, k i = K) (hl : ∑ i, l i = K+1) (hkl : ∀ i, k i ≤ l i) :
    sqrt (Q l) ≤ sqrt (Q k) + 1 := by
  have diff : ∑ i, ((l i : ℝ)-k i) = 1 := by
    rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,hl,hk]
    push_cast
    ring
  have mono (i : Fin m) : 0 ≤ (l i : ℝ)-k i :=
    sub_nonneg.mpr (by exact_mod_cast hkl i)
  have est : Q l - Q k ≤ 2 * sqrt (Q k) + 1 := by
    unfold Q
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ i, (2 * sqrt (Q k) + 1) * ((l i : ℝ)-k i) := by
        apply sum_le_sum
        intro i _
        have add : (l i : ℝ)-k i ≤ 1 :=
          (single_le_sum (fun j _ => mono j) (mem_univ i)).trans_eq diff
        have sq : (k i : ℝ)^2 ≤ Q k :=
          single_le_sum (f := fun j => (k j : ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
        have hi : (k i:ℝ) ≤ sqrt (Q k) := by
          simpa using (sqrt_le_sqrt sq)
        linarith only [mul_le_mul_of_nonneg_right
          (show (l i:ℝ)+k i ≤ 2*sqrt (Q k)+1 by linarith only [hi,add]) (mono i)]
      _ = _ := by rw [← mul_sum,diff,mul_one]; rfl
  apply (sqrt_le_iff).mpr
  exact ⟨by positivity,by linarith only [est,sq_sqrt (score_nonneg k)]⟩

private lemma speed_step {k l : Fin m → ℕ} (hc : 0 < c)
    (hk : ∑ i, k i = K) (hl : ∑ i, l i = K+1) (hkl : ∀ i, k i ≤ l i) :
    speed c l ≤ speed c k + sqrt c / sqrt m := by
  unfold speed
  rcases le_total (sqrt (3*c)) (sqrt (c*Q k/m)) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
  rw [min_eq_right h]
  apply (min_le_right _ _).trans
  rw [sqrt_div (mul_nonneg hc.le (score_nonneg l)),
    sqrt_div (mul_nonneg hc.le (score_nonneg k)),sqrt_mul hc.le,sqrt_mul hc.le,← add_div]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left
    (score_step hk hl hkl) (sqrt_nonneg c)

private lemma speed_loss (hm : (0:ℝ) < m) (hc : 0 < c) (k : Fin m → ℕ) :
    sqrt (3*c) - speed c k ≤ sqrt (c/3) * max 0 (3*m-Q k) / m := by
  let b := sqrt (3*c)
  let v := sqrt (c*Q k/m)
  have hb : 0 < b := by unfold b; positivity
  have hv : 0 ≤ v := sqrt_nonneg _
  have hb2 : b^2 = 3*c := sq_sqrt (by positivity)
  have hv2 : v^2 = c*Q k/m := sq_sqrt (div_nonneg
    (mul_nonneg hc.le (score_nonneg k)) hm.le)
  have mix : b*sqrt (c/3) = c := by
    unfold b
    rw [← sqrt_mul (by positivity : 0 ≤ 3*c),show 3*c*(c/3) = c^2 by ring,
      sqrt_sq hc.le]
  change b - min b v ≤ _
  rcases le_total b v with h|h
  · rw [min_eq_left h,sub_self]
    positivity
  rw [min_eq_right h,le_div_iff₀ hm]
  apply le_of_mul_le_mul_left _ hb
  rw [← mul_assoc b (sqrt (c/3)),mix]
  have hq := (eq_div_iff hm.ne').mp hv2
  linarith only [hq,mul_nonneg (mul_nonneg hv (sub_nonneg.mpr h)) hm.le,
    congrArg (fun y : ℝ => y*m) hb2,
    mul_le_mul_of_nonneg_left (le_max_right 0 (3*m-Q k)) hc.le]

private lemma step_gap {k l : Fin m → ℕ} (hm : (0:ℝ) < m) (hc : 0 < c) (hx : 0 < x)
    (hk : ∑ i, k i = K) (hl : ∑ i, l i = K+1) (hkl : ∀ i, k i ≤ l i)
    (fail : 2*x*speed c k + M*(x^2/m) < (m:ℝ)+1-K) :
    gap m (K+1) c M x ≤ ceilingGap c x l := by
  have s := mul_le_mul_of_nonneg_left (speed_step hc hk hl hkl)
    (show 0 ≤ 2*x by positivity)
  have q := mul_le_mul_of_nonneg_left (speed_loss hm hc l)
    (show 0 ≤ 2*x by positivity)
  unfold gap ceilingGap
  push_cast
  simp only [div_eq_mul_inv] at s q fail ⊢
  linarith only [s,q,fail]

/-- An index remembers the total and the vector only, without any history. -/
private abbrev Ticket (m : ℕ) (c M x : ℝ) :=
  Σ j : Fin (m+2), ↥(stopped m j.val c M x)

private def counts (a : Ticket m c M x) (i : Fin m) : ℕ := (a.2.val i).val

private lemma total (a : Ticket m c M x) : ∑ i, counts a i = a.1.val :=
  (mem_filter.mp (mem_filter.mp a.2.property).1).2

private lemma large_total (hw : shiftOK m c M x) (a : Ticket m c M x) :
    (m:ℝ)/2 ≤ (a.1.val : ℝ) := by
  have g : 0 ≤ gap m a.1.val c M x := (mem_filter.mp a.2.property).2.1
  unfold gap at g
  linarith only [g,hw.2.1]

private lemma speed_lower (hm : (0:ℝ) < m) (hc : 0 < c)
    (hw : shiftOK m c M x) (a : Ticket m c M x) :
    sqrt (c/2) ≤ speed c (counts a) := by
  have h : (m:ℝ)/2 ≤ Q (counts a) := by
    refine (large_total hw a).trans ?_
    rw [← total a,Nat.cast_sum]
    exact sum_le_sum fun i _ => by
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (counts a i)
  apply le_min (sqrt_le_sqrt (by linarith only [hc]))
  apply sqrt_le_sqrt
  rw [le_div_iff₀ hm]
  linarith only [mul_le_mul_of_nonneg_left h hc.le]

/-- Choose the largest quota admitting a failing allocation, then advance
it by one. The predecessor and successor are nested through ties. -/
private lemma cross_quota (hm : 0 < m) (hz : 0 < Z) (hc : 0 < c) (hM : 0 ≤ M)
    (hx : 1 ≤ x) (hw : shiftOK m c M x) {z : Vec m} (hzz : ∀ i, 0 ≤ z i ∧ z i ≤ Z) :
    ∃ (a : Ticket m c M x) (w : ℝ),
      (m:ℝ)+1-a.1.val ≤ 2*x*speed c (counts a) + M*(x^2/m) ∧
      0 ≤ w ∧ w ≤ Z ∧
      ∀ i, (counts a i:ℝ)*w ≤ z i ∧ z i ≤ ((counts a i:ℝ)+1)*w := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hx' := zero_lt_one.trans_le hx
  let F := (range (m+1)).filter fun N => ∃ (k : Fin m → ℕ) (w : ℝ),
    ∑ i, k i = N ∧ 0 ≤ w ∧
    (∀ i, (k i:ℝ)*w ≤ z i ∧ z i ≤ ((k i:ℝ)+1)*w) ∧
    2*x*speed c k + M*(x^2/m) < (m:ℝ)+1-N
  have bound (k : Fin m → ℕ) : 2*x*speed c k + M*(x^2/m) ≤ 2*x*sqrt (3*c)+M*(x^2/m) :=
    add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) le_rfl
  have ne : F.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),fun _ => 0,Z,
      by simp,hz.le,fun i => by simpa using hzz i,?_⟩⟩
    rw [Nat.cast_zero]
    exact ((bound _).trans hw.2.1).trans_lt (by linarith)
  let N := F.max' ne
  obtain ⟨hN,k,w,hk,hw₀,hit,fail⟩ := mem_filter.mp (show N ∈ F from F.max'_mem ne)
  have hNm := mem_range.mp hN
  obtain ⟨l,u,hl,hu,hkl,hit'⟩ := U6.extendComp (fun i => (hzz i).1)
    hk hw₀ hit (Nat.le_succ N)
  have pass : (m:ℝ)+1-((N+1:ℕ):ℝ) ≤ 2*x*speed c l + M*(x^2/m) := by
    by_contra! hf
    have sp : 0 ≤ speed c l := le_min (sqrt_nonneg _) (sqrt_nonneg _)
    have nlt : ((N+1:ℕ):ℝ) < (m:ℝ)+1 := by
      linarith only [hf,show 0 ≤ 2*x*speed c l + M*(x^2/m) by positivity]
    have mem : N+1 ∈ F := mem_filter.mpr
      ⟨mem_range.mpr (by exact_mod_cast nlt),l,u,hl,hu,hit',hf⟩
    exact (Nat.not_succ_le_self N) (F.le_max' _ mem)
  have hli (i) : l i ≤ N+1 :=
    (single_le_sum (f:=l) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hl
  let f : Fin m → Fin (N+1+1) := fun i => ⟨l i,Nat.lt_succ_of_le (hli i)⟩
  have mem : f ∈ stopped m (N+1) c M x := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,sub_nonneg.mpr (pass.trans (bound l)),
      step_gap hm' hc hx' hk hl hkl fail⟩
  have uz : u ≤ Z := by
    by_contra! gt
    have Hall (i) : l i = 0 := by
      by_contra hn
      have hlo : (1:ℝ) ≤ l i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact gt.not_ge ((le_mul_of_one_le_left hu hlo).trans ((hit' i).1.trans (hzz i).2))
    simp [Hall] at hl
  exact ⟨⟨⟨N+1,Nat.succ_lt_succ hNm⟩,⟨f,mem⟩⟩,u,pass,hu,uz,hit'⟩

/-- The shift is paid either by the cubic term or by the mesh reserve. -/
private lemma shift_payment {d v t : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hv : v ≤ sqrt (3*c)) (small : M*d ≤ sqrt (3*c)/4) :
    M*d^2*t ≤ 4*M*(3*c)*t^3 + (2/3)*(d-v*t)^2 := by
  let b := sqrt (3*c)
  have hb : 0 ≤ b := sqrt_nonneg _
  have hb2 : b^2 = 3*c := sq_sqrt (by positivity)
  rcases le_total d (2*b*t) with h|h
  · have e : d^2 ≤ (2*b*t)^2 := pow_le_pow_left₀ hd h _
    rw [mul_pow,mul_pow,hb2] at e
    linarith only [mul_le_mul_of_nonneg_right e (mul_nonneg hM ht),sq_nonneg (d-v*t)]
  · have lo : d/2 ≤ d-v*t := by
      change v ≤ b at hv
      linarith only [h,mul_le_mul_of_nonneg_right hv ht]
    have sq := pow_le_pow_left₀ (by positivity : 0 ≤ d/2) lo 2
    change M*d ≤ b/4 at small
    linarith only [sq,sq_nonneg d,mul_le_mul_of_nonneg_right h hd,
      mul_le_mul_of_nonneg_right small (mul_nonneg hd ht),
      show 0 ≤ 4*M*(3*c)*t^3 by positivity]

private lemma speed_payment (hm : (0:ℝ) < m) (hc : 0 < c) (k : Fin m → ℕ) :
    speed c k ^2 * m ≤ c*Q k := by
  have h : 0 ≤ speed c k := le_min (sqrt_nonneg _) (sqrt_nonneg _)
  have v : speed c k ≤ sqrt (c*Q k/m) := min_le_right _ _
  have e := pow_le_pow_left₀ h v 2
  rw [sq_sqrt (div_nonneg (mul_nonneg hc.le (score_nonneg k)) hm.le)] at e
  exact (le_div_iff₀ hm).mp e

private lemma stopped_price {t : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hM : 0 ≤ M) (hx : 1 ≤ x) (hw : shiftOK m c M x)
    (hh : shifted h Z c M) (a : Ticket m c M x) (ht : 0 ≤ t)
    (inside : ∀ i, (counts a i:ℝ)*t ≤ Z)
    (pass : (m:ℝ)+1-a.1.val ≤ 2*x*speed c (counts a) + M*(x^2/m)) :
    let v := speed c (counts a)
    ∑ i, (((counts a i:ℝ)+1)*(t+U6.radius m v (x/m) t) - h ((counts a i:ℝ)*t))
      ≤ (m:ℝ)*(x/m)^2 := by
  intro v
  let k := counts a
  let n := a.1.val
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn : ∑ i, (k i:ℝ) = n := by exact_mod_cast total a
  have hnm : n ≤ m+1 := Nat.le_of_lt_succ a.1.isLt
  have cube : (m:ℝ)/2 ≤ ∑ i, (k i:ℝ)^3 := by
    refine (large_total hw a).trans ?_
    change (n:ℝ) ≤ _
    rw [← hn]
    exact sum_le_sum fun i _ => by
      exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) (k i)
  let d := x/m
  have hd : 0 ≤ d := div_nonneg (zero_le_one.trans hx) hm'.le
  have defPrice : (m:ℝ)+1-n ≤ 2*m*d*v + M*m*d^2 := by
    refine pass.trans_eq ?_
    change 2*x*v + M*(x^2/m) = _
    unfold d
    field_simp
  have hrad := U6.radiusPrice (v:=v) (D:=d) hm ht hnm
  have vpay : v^2 * m ≤ c*Q k := speed_payment hm' hc k
  have shift := shift_payment hc hM hd ht (show v ≤ sqrt (3*c) from min_le_left _ _) hw.2.2
  calc
    _ ≤ ∑ i, (((k i:ℝ)+1)*(t+U6.radius m v d t) -
        (2*((k i:ℝ)*t)+c*((k i:ℝ)*t)^2+8*M*(3*c)*((k i:ℝ)*t)^3)) :=
      sum_le_sum fun i _ => sub_le_sub_left (hh _ (mul_nonneg (Nat.cast_nonneg _) ht)
        (inside i)) _
    _ = ((n:ℝ)+m)*(t+U6.radius m v d t) -
        (2*((n:ℝ)*t)+c*(Q k*t^2)+8*M*(3*c)*((∑ i, (k i:ℝ)^3)*t^3)) := by
      simp only [Q,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,mul_pow,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hn]
    _ ≤ (m:ℝ)*d^2 := by
      linarith only [ht,hrad,mul_le_mul_of_nonneg_right defPrice ht,
        mul_le_mul_of_nonneg_right vpay (sq_nonneg t),
        mul_le_mul_of_nonneg_right cube (show 0 ≤ 8*M*(3*c)*t^3 by positivity),
        mul_le_mul_of_nonneg_left shift hm'.le]

private lemma ticket_card (m : ℕ) (c M x : ℝ) :
    (Fintype.card (Ticket m c M x) : ℝ) =
      ∑ K ∈ range (m+2), ((stopped m K c M x).card : ℝ) := by
  simp only [Ticket,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum]
  exact Fin.sum_univ_eq_sum_range (fun K => ((stopped m K c M x).card : ℝ)) _

/-- For each admissible allocation choose its own mesh. The total number
of labels is bounded by the number of allocations times a uniform mesh bound. -/
theorem stoppedCover {m : ℕ} {Z c M x : ℝ} {h : ℝ → ℝ}
    (hm : 2 ≤ m) (hz : 0 < Z) (hc : 0 < c) (hM : 0 ≤ M) (hx : 1 ≤ x)
    (hw : shiftOK m c M x) (hh : shifted h Z c M) :
    ∃ (L : Type) (_ : Fintype L), Nonempty (Cover m L Z ((x/m)^2) h) ∧
      (Fintype.card L:ℝ) ≤ (∑ K ∈ range (m+2), ((stopped m K c M x).card : ℝ)) *
        (U6.meshBound6 Z (sqrt (c/2)) (sqrt (3*c)) * m / sqrt x) := by
  classical
  have hm0 : 0 < m := by omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  let v (a : Ticket m c M x) := speed c (counts a)
  let R := U6.meshBound6 Z (sqrt (c/2)) (sqrt (3*c)) * m / sqrt x
  have net (a : Ticket m c M x) :
      ∃ n : ℕ, (n:ℝ) ≤ R ∧ U6.ScaleNet m n (v a) (x/m) Z := by
    have hlow : sqrt (c/2) ≤ v a := speed_lower hm' hc hw a
    have hhigh : v a ≤ sqrt (3*c) := min_le_left _ _
    have hp : 0 < sqrt (c/2) := by positivity
    obtain ⟨n,hn,mesh⟩ := U6.adaptiveMesh hz.le (hp.trans_le hlow) hx hw.1
    exact ⟨n,hn.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (U6.fixedMesh6 hz hp hlow hhigh) hm'.le) (sqrt_nonneg x)),mesh⟩
  choose n bound nets using net
  unfold U6.ScaleNet at nets
  choose T hT fit using nets
  let L := Σ a : Ticket m c M x, Fin (n a)
  refine ⟨L,inferInstance,?_,?_⟩
  · let lo (a : L) (i : Fin m) := (counts a.1 i:ℝ) * T a.1 a.2
    let hi (a : L) (i : Fin m) :=
      ((counts a.1 i:ℝ)+1)*(T a.1 a.2 + U6.radius m (v a.1) (x/m) (T a.1 a.2))
    have hzero : 0 ≤ h 0 := by simpa using hh 0 le_rfl hz.le
    refine U6.discard hzero lo hi ?_ ?_
    · rintro ⟨a,j⟩ i
      exact ⟨mul_nonneg (Nat.cast_nonneg _) (hT a j).1,
        mul_le_mul (le_add_of_nonneg_right zero_le_one)
          (le_add_of_nonneg_right (U6.radius_nonneg _ _ _ (hT a j).1))
          (hT a j).1 (by positivity)⟩
    · intro z hzz
      obtain ⟨a,w,pass,hw₀,hwZ,hit⟩ := cross_quota hm0 hz hc hM hx hw hzz
      obtain ⟨j,hj,hj'⟩ := fit a w hw₀ hwZ
      have low (i : Fin m) : (counts a i:ℝ) * T a j ≤ z i :=
        (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)).trans (hit i).1
      exact ⟨⟨a,j⟩,stopped_price hm0 hc hM hx hw hh a (hT a j).1
        (fun i => (low i).trans (hzz i).2) pass,
        fun i => ⟨low i,(hit i).2.trans (mul_le_mul_of_nonneg_left hj' (by positivity))⟩⟩
  · calc
      (Fintype.card L:ℝ) = ∑ a : Ticket m c M x, (n a : ℝ) := by
        simp only [L,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
      _ ≤ ∑ _ : Ticket m c M x, R := sum_le_sum (fun a _ => bound a)
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,ticket_card]

#print axioms stoppedCover
end ArcCost.Endpoint.Wide
end
