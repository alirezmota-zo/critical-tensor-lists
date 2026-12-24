import U6Mesh

/-! A common adaptive net at both composition totals. The exceptional
branch uses the integer inequality k² ≥ k to pay for wider boxes. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
namespace U6
set_option maxHeartbeats 1800000

variable {m n K : ℕ} {Z c D A B H v t : ℝ} {h : ℝ → ℝ}

lemma radius_nonneg (m : ℕ) (v D : ℝ) (ht : 0 ≤ t) :
    0 ≤ radius m v D t := by unfold radius; positivity

lemma radiusPrice (hm : 0 < m) (ht : 0 ≤ t) (hn : n ≤ m+1) :
    ((n:ℝ)+m)*radius m v D t ≤ (t + m*(D-v*t)^2)/3 := by
  have hnm : (n:ℝ)+m ≤ 3*m := by
    have h : (n:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hn
    have h' : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine (mul_le_mul_of_nonneg_right hnm (radius_nonneg m v D ht)).trans_eq ?_
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  unfold radius
  field_simp
  ring

lemma adaptivePrice {k : Fin m → ℕ} (hm : 0 < m) (hc : 0 < c)
    (hv : 0 < v) (hd : 0 ≤ D) (hv' : v^2 = c*A) (ha : A < 3)
    (support : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s)
    (ht : 0 ≤ t) (inside : ∀ i, (k i:ℝ)*t ≤ Z)
    (hkm : ∑ i, k i ≤ m+1)
    (choice : ((∑ i, k i = K ∧ A*m ≤ ∑ i, (k i:ℝ)^2) ∨ ∑ i, k i = m+1))
    (hdef : (m:ℝ)+1-K ≤ 2*v*D*m) :
    ∑ i, (((k i:ℝ)+1)*(t+radius m v D t) - h ((k i:ℝ)*t)) ≤ (m:ℝ)*D^2 := by
  let n := ∑ i, k i
  have hn : ∑ i, (k i:ℝ) = n := by exact_mod_cast (rfl : ∑ i, k i = n)
  have hrad := radiusPrice (v:=v) (D:=D) hm ht hkm
  calc
    _ ≤ ∑ i, (((k i:ℝ)+1)*(t+radius m v D t) -
        (2*((k i:ℝ)*t)+c*((k i:ℝ)*t)^2)) := by
      exact sum_le_sum fun i _ => sub_le_sub_left
        (support _ (by positivity) (inside i)) _
    _ = ((n:ℝ)+m)*(t+radius m v D t) -
        (2*((n:ℝ)*t)+c*((∑ i, (k i:ℝ)^2)*t^2)) := by
      simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,mul_pow,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hn]
    _ ≤ _ := by
      change ((n:ℝ)+m)*radius m v D t ≤ _ at hrad
      rcases choice with ⟨he,hge⟩ | he
      · have hdef' : (m:ℝ)+1-n ≤ 2*v*D*m := by
          rw [show n = K from he]
          exact hdef
        have hp : v^2*(m:ℝ)*t^2 ≤ c*(∑ i, (k i:ℝ)^2)*t^2 := by
          rw [hv',mul_assoc c]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge hc.le) (sq_nonneg _)
        have hs' : 0 ≤ (m:ℝ)*(D-v*t)^2 := by positivity
        linarith only [ht,hrad,hs',hp,mul_le_mul_of_nonneg_right hdef' ht]
      · have he' : (n:ℝ) = (m:ℝ)+1 := by exact_mod_cast (show n = m+1 from he)
        have hsum : (m:ℝ) ≤ ∑ i, (k i:ℝ)^2 := by
          have h : ∑ i, (k i:ℝ) ≤ ∑ i, (k i:ℝ)^2 :=
            sum_le_sum fun i _ => by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (k i)
          linarith only [h,hn,he']
        have hcurv : v^2 ≤ 3*c := by
          linarith only [hv',mul_le_mul_of_nonneg_left ha.le hc.le]
        linarith only [ht,hrad,congrArg (fun x : ℝ => x*t) he',
          mul_le_mul_of_nonneg_right hcurv (by positivity : 0 ≤ (m:ℝ)*t^2),
          mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ c*t^2),
          (show 0 ≤ (m:ℝ)*D^2 by positivity),(show 0 ≤ (m:ℝ)*D*v*t by positivity)]

abbrev AdaptiveBoxes (m n K : ℕ) (H B : ℝ) := Fin n × Pick m K H B

theorem adaptiveCover
    (hm : 0 < m) (hz : 0 < Z) (hc : 0 < c)
    (hv : 0 < v) (hd : 0 ≤ D) (hv' : v^2 = c*A) (ha : A < 3)
    (support : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s)
    (hk : 0 < K) (hkm : K ≤ m+1)
    (hh : 0 ≤ H) (hmargin : H*((m:ℝ)+1-K) ≤ (B-A)*m)
    (hdef : (m:ℝ)+1-K ≤ 2*v*D*m)
    (hnet : ScaleNet m n v D Z) :
    Nonempty (Cover m (AdaptiveBoxes m n K H B) Z (D^2) h) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨T,hT,net⟩ := hnet
  let lo (a : AdaptiveBoxes m n K H B) (i : Fin m) :=
    (units a.2 i:ℝ) * T a.1
  let hi (a : AdaptiveBoxes m n K H B) (i : Fin m) :=
    ((units a.2 i:ℝ)+1)*(T a.1+radius m v D (T a.1))
  have hzero : 0 ≤ h 0 := by simpa using support 0 le_rfl hz.le
  refine discard hzero lo hi ?_ ?_
  · rintro ⟨j,f⟩ i
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (hT j).1,
      mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (le_add_of_nonneg_right (radius_nonneg _ _ _ (hT j).1)) (hT j).1 (by positivity)⟩
  · intro z hzz
    obtain ⟨f,w,hp,hk',choice,hw,hit⟩ :=
      chooseComp (fun i => (hzz i).1) hk hkm hh hmargin
    let k := units f
    have hu : w ≤ Z := by
      by_contra! hbad
      have hall : ∀ j, units f j = 0 := by
        intro j
        by_contra hx
        have h1 : (1:ℝ) ≤ units f j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
        exact (not_le.mpr hbad) ((le_mul_of_one_le_left hw h1).trans
          ((hit j).1.trans (hzz j).2))
      simp [hall] at hp
    obtain ⟨j,hj,hj'⟩ := net w hw hu
    have low (l : Fin m) : (k l:ℝ)*T j ≤ z l :=
      (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (k l))).trans (hit l).1
    exact ⟨(j,f),adaptivePrice hm hc hv hd hv' ha support (hT j).1
      (fun l => (low l).trans (hzz l).2) hk' choice hdef,
      fun l => ⟨low l,(hit l).2.trans (mul_le_mul_of_nonneg_left hj' (by positivity))⟩⟩

theorem adaptiveSize (hz : 0 < Z)
    (cov : Nonempty (Cover m (AdaptiveBoxes m n K H B) Z (D^2) h)) :
    0 < sInf (sizes Z h m (D^2)) ∧
    (↑(sInf (sizes Z h m (D^2))):ℝ) ≤ (n:ℝ)*
        (((comps m K).card:ℝ) + ((rare m H B).card:ℝ)) := by
  classical
  let L := AdaptiveBoxes m n K H B
  have hs : Fintype.card L ∈ sizes Z h m (D^2) := ⟨L,inferInstance,cov,rfl⟩
  constructor
  · obtain ⟨T,inst,⟨C⟩,he⟩ := Nat.sInf_mem (Set.nonempty_of_mem hs)
    obtain ⟨j,_⟩ := C.covers (fun _ => 0) (fun _ => ⟨le_rfl,hz.le⟩)
    rw [he]
    exact Fintype.card_pos_iff.mpr ⟨j⟩
  · have hcmp := Nat.sInf_le hs
    simp only [L,AdaptiveBoxes,Pick,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_sum,Fintype.card_coe] at hcmp
    exact_mod_cast hcmp

#print axioms adaptiveCover
#print axioms adaptiveSize
end U6
end ArcCost.Endpoint
