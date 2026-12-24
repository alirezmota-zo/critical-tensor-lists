import AttainedExcess
import EndpointPadding
open Filter Topology Finset Real
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1500000
variable {n : ℕ} {Z a : ℝ} {h : ℝ → ℝ} {L : Type} [Fintype L] [Nonempty L]

omit [Nonempty L] in
lemma noZero (hn : 0 < n) (hz : 0 < Z) (h0 : h 0 = 0) (C : Cover n L Z 0 h) : False := by
  have small (l : L) :
      ∀ᶠ t : ℝ in atTop, ¬ ∀ i, C.lo l i ≤ cap t ∧ cap t ≤ C.hi l i := by
    by_cases e : ∀ i, C.lo l i = 0
    · have u := C.cost l
      simp only [e,h0,sub_zero,mul_zero] at u
      let j : Fin n := ⟨0,hn⟩
      have v : C.hi l j ≤ 0 := le_trans
        (single_le_sum (f:=C.hi l) (fun i _ => (C.valid l i).1.trans (C.valid l i).2)
          (mem_univ j)) u
      exact Eventually.of_forall fun t q => (exp_pos _).not_ge ((q j).2.trans v)
    · push Not at e
      obtain ⟨i,hi⟩ := e
      have pos : 0 < C.lo l i := lt_of_le_of_ne (C.valid l i).1 (Ne.symm hi)
      filter_upwards [cap_zero.eventually_lt_const pos] with t ht
      exact fun q => (not_le.mpr ht) (q i).1
  obtain ⟨t,ht,hm⟩ := ((cap_zero.eventually_lt_const hz).and
    (eventually_all.mpr small)).exists
  obtain ⟨l,g⟩ := C.covers (fun _ => cap t) (fun _ => ⟨(exp_pos _).le,le_of_lt ht⟩)
  exact hm l g

lemma countFits (H : Slopes Z a h) (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) :
    countLog Z h n δ ≤ Real.log (Fintype.card L) ↔ Nonempty (Cover n L Z δ h) := by
  classical
  obtain ⟨x,hx⟩ := (cap_zero.eventually_lt_const hd).exists
  have ne : (sizes Z h n δ).Nonempty := by
    obtain ⟨_,J,i,⟨C⟩,_⟩ := coverExists H.slope H.support Z hn x
    exact ⟨_,J,i,⟨⟨C.lo,C.hi,C.valid,fun l =>
      (C.cost l).trans (mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg _)),C.covers⟩⟩,rfl⟩
  obtain ⟨K,k,⟨C⟩,e⟩ := Nat.sInf_mem ne
  obtain ⟨l,_⟩ := C.covers (fun _ => 0) (fun _ => ⟨le_rfl,H.length.le⟩)
  have : Nonempty K := ⟨l⟩
  rw [countLog,e,Real.log_le_log_iff (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K))
    (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card L)),Nat.cast_le]
  constructor
  · intro g
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le g
    let r := Function.invFun f
    have rf : Function.LeftInverse r f := Function.leftInverse_invFun f.injective
    refine ⟨⟨C.lo ∘ r,C.hi ∘ r,fun j => C.valid (r j),fun j => C.cost (r j),?_⟩⟩
    intro z hz
    obtain ⟨j,hj⟩ := C.covers z hz
    exact ⟨f j,by simp only [Function.comp_apply,rf j]; exact hj⟩
  · intro c
    rw [← e]
    exact Nat.sInf_le (show Fintype.card L ∈ sizes Z h n δ from ⟨L,inferInstance,c,rfl⟩)

namespace Physical
variable (p : Physical) {a b : ℕ}

theorem positive (H : p.Match a b) (hn : 0 < n) : 0 < p.excess a b n L := by
  have g := p.attained (L:=L) H hn
  apply lt_of_not_ge
  intro h
  obtain ⟨C⟩ := p.toIntervals H (p.mono g h)
  exact noZero hn p.Z_pos p.h_zero C

theorem threshold (H : p.Match a b) (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) :
    p.excess a b n L ≤ δ ↔ countLog p.Z p.h n δ ≤ Real.log (Fintype.card L) := by
  rw [p.excess_iff H hn,p.intervals H,countFits p.slopes hn hd]

theorem phases (H : p.Match a b) (l : ℕ → ℕ) (hl : ∀ m, 0 < l m) {r : ℝ}
    (rate : Tendsto (fun m : ℕ => Real.log (l m) / m) atTop (𝓝 r)) :
    let E := fun m => p.excess a b m (Fin (l m))
    let c := entropy (p.κ-1)
    (r < c → ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, d < E m) ∧
    (r = c → Tendsto E atTop (𝓝 0)) ∧
    (c < r → Tendsto E atTop (𝓝 0) ∧
       Tendsto (fun m => depth (E m)/m) atTop (𝓝 (r-c))) := by
  intro E c
  have inv (m : ℕ) (hm : 0 < m) (δ : ℝ) (hd : 0 < δ) :
      E m ≤ δ ↔ countLog p.Z p.h m δ ≤ Real.log (l m) := by
    let _ : NeZero (l m) := ⟨(hl m).ne'⟩
    simpa only [Fintype.card_fin] using p.threshold (L:=Fin (l m)) H hm hd
  refine transition p.slopes (E:=E) (B:=fun m => Real.log (l m))
    (fun m x hm => inv m hm _ (exp_pos _)) ?_ rate p.Z_pos (padding p.slopes inv)
  intro m hm
  let _ : NeZero (l m) := ⟨(hl m).ne'⟩
  exact p.positive (L:=Fin (l m)) H hm

#print axioms countFits
#print axioms positive
#print axioms threshold
#print axioms phases
end Physical
end ArcCost.Endpoint
end
