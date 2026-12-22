import EndpointMinimum

/-! Padding from an attained cover. -/
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1200000

variable {Z a : ℝ} {h : ℝ → ℝ}

def append {n : ℕ} {L : Type} {δ : ℝ} (C : Cover n L Z δ h) (k : ℕ)
    (hn : 0 < n) (hz : 0 < Z) (hh : 0 ≤ h 0) :
    Cover (n+k) L Z (((n:ℝ)*δ + k*Z)/(n+k)) h where
  lo j := Fin.addCases (C.lo j) (fun _ => 0)
  hi j := Fin.addCases (C.hi j) (fun _ => Z)
  valid j := by
    intro i
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i
    · simpa using C.valid j l
    · simp [hz.le]
  cost j := by
    rw [Fin.sum_univ_add,Nat.cast_add,mul_div_cancel₀ _ (by positivity : (n:ℝ)+k ≠ 0)]
    simp only [Fin.addCases_left,Fin.addCases_right,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact add_le_add (C.cost j) (mul_le_mul_of_nonneg_left
      (sub_le_self Z hh) (Nat.cast_nonneg _))
  covers z hz' := by
    obtain ⟨j,hj⟩ := C.covers (fun l => z (Fin.castAdd k l)) (fun l => hz' _)
    refine ⟨j,?_⟩
    intro i
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i
    · simpa using hj l
    · simpa using hz' (Fin.natAdd n r)

theorem padding (H : Slopes Z a h) {E B : ℕ → ℝ}
    (inv : ∀ m : ℕ, 0 < m → ∀ d : ℝ, 0 < d →
      (E m ≤ d ↔ countLog Z h m d ≤ B m))
    (m n : ℕ) (hn : 0 < n) (hnm : n ≤ m) (x : ℝ)
    (hx : countLog Z h n (cap x) ≤ B m) :
    (m:ℝ)*E m ≤ n*cap x + ((m:ℝ)-n)*Z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
  obtain ⟨L,i,⟨C⟩,he⟩ := (minimumLaw H.length H.slope H.support).attained n hn x
  let D := append C k hn H.length (by simpa using H.support 0 le_rfl)
  let d : ℝ := ((n:ℝ)*cap x + k*Z)/(n+k)
  have hd : 0 < d := by
    have := H.length
    unfold d cap
    positivity
  have hmin : sInf (sizes Z h (n+k) d) ≤ Fintype.card L :=
    Nat.sInf_le (show Fintype.card L ∈ sizes Z h (n+k) d from ⟨L,i,⟨D⟩,rfl⟩)
  have hpos : 0 < sInf (sizes Z h (n+k) d) := by
    obtain ⟨J,_,⟨C'⟩,he'⟩ := Nat.sInf_mem
      (show (sizes Z h (n+k) d).Nonempty from ⟨_,L,i,⟨D⟩,rfl⟩)
    obtain ⟨j,_⟩ := C'.covers (fun _ => 0) (fun _ => ⟨le_rfl,H.length.le⟩)
    have : Nonempty J := ⟨j⟩
    rw [he']
    exact Fintype.card_pos
  have hl := (inv (n+k) (by omega) d hd).mpr ((log_le_log
    (show (0:ℝ) < ↑(sInf (sizes Z h (n+k) d)) by exact_mod_cast hpos)
    (Nat.cast_le.mpr hmin)).trans (he.symm.trans_le hx))
  push_cast
  rw [add_sub_cancel_left]
  exact (le_div_iff₀' (by positivity : 0 < (n:ℝ)+k)).mp hl

#print axioms padding
end ArcCost.Endpoint

