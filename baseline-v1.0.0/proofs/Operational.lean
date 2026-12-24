import ArticulationCheck
import Attainment
open Finset Filter
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1700000
variable {U I L : Type} [Fintype U] [Nontrivial U] [Fintype I] [Fintype L] [Nonempty L]
  (A B C D : I → U) (a b : I → ℕ) (F : Type) [Field F] (p q : I → ℝ)
def Fixed (L : Type) [Fintype L] (M : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ w : L → I × Fin 4 → ℕ,
    (∀ l e, 0 < w l e) ∧ (∀ l, pay p q (w l) ≤ n*(M+ε)) ∧
    Scheme A B C D a b F n L id w

def Flexible (L : Type) (M : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
   ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (v : J → L) (w : L → I × Fin 4 → ℕ),
    (∀ l e, 0 < w l e) ∧ (∀ l, pay p q (w l) ≤ n*(M+ε)) ∧
    Real.logb 2 (Fintype.card J) ≤ n*ε ∧ Scheme A B C D a b F n J v w

def Capped (L : Type) (N : ℕ → ℕ) (M : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
   ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (v : J → L) (w : L → I × Fin 4 → ℕ),
    (∀ l e, 0 < w l e) ∧ (∀ l, pay p q (w l) ≤ n*(M+ε)) ∧
    Fintype.card J ≤ N n ∧ Scheme A B C D a b F n J v w

omit [Fintype U] [Nontrivial U] [Fintype I] in
lemma treeGeometry (tree : SquareTree A B C D) : Geometry A B C D a b :=
  ⟨tree.cut,tree.place a b⟩
variable {A B C D a b F p q} {M : ℝ}

omit [Nontrivial U] in
theorem soften (h : Fixed A B C D a b F p q L M) :
    Flexible A B C D a b F p q L M := by
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.logb 2 (Fintype.card L)/ε)
  filter_upwards [eventually_ge_atTop k,h ε he] with n hn H
  obtain ⟨w,hw,c,s⟩ := H
  exact ⟨L,inferInstance,inferInstance,id,w,hw,c,
    (div_le_iff₀ he).mp (hk.le.trans (by exact_mod_cast hn)),s⟩

omit [Nonempty L] in
theorem necessary (tree : SquareTree A B C D) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : Flexible A B C D a b F p q L M) : BoxAt a b p q L M := by
  apply closedBudget hp hq
  intro ε he
  let V := W a b + Fintype.card U
  have hV : 0 ≤ V := by unfold V W; positivity
  have hP : 0 ≤ mass p q := sum_nonneg fun i _ => add_nonneg (hp i) (hq i)
  let t := ε/(1+V*mass p q)
  have ht : 0 < t := by unfold t; positivity
  let η := min (t^2) (ε/2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨n,hn,J,wJ,pJ,v,w,hw,cp,j,sch⟩ :=
    ((eventually_gt_atTop (0:ℕ)).and (h η hη)).exists
  let δ := t*V/2
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have j' := j.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hn'.le)
  refine ⟨inflated (first ∘ w) n δ, inflated (second ∘ w) n δ,
    inflatedCover A B C D a b F (treeGeometry A B C D a b tree) J v w hw hn sch ht j',
    ?_,?_,fun l => ?_⟩
  · exact fun l i => add_nonneg (div_nonneg
      (add_nonneg (weight_pos (hw l) (i,0)) (weight_pos (hw l) (i,1))) hn'.le) hd
  · exact fun l i => add_nonneg (div_nonneg
      (add_nonneg (weight_pos (hw l) (i,2)) (weight_pos (hw l) (i,3))) hn'.le) hd
  · rw [priceInflation]
    have u : pay p q (w l)/n ≤ M+η := by
      rw [div_le_iff₀ hn',mul_comm]; exact cp l
    have e : t*(1+V*mass p q)=ε := div_mul_cancel₀ _ (by positivity)
    unfold δ
    linarith only [u,e,ht,show η ≤ ε/2 from min_le_right _ _]

omit [Nonempty L] in
theorem sufficient (F : Type) [Field F] (tree : SquareTree A B C D)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hM : 0 ≤ M)
    (h : BoxAt a b p q L M) : Fixed A B C D a b F p q L M := by
  obtain ⟨x,y,c,hx,hy,w⟩ := h
  exact fun _ he => actualSupply A B C D a b F tree.connected p q hp hq x y c hx hy hM w he

theorem operational (F : Type) [Field F] (tree : SquareTree A B C D)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hM : 0 ≤ M) :
    (Fixed A B C D a b F p q L M ↔ BoxAt a b p q L M) ∧
    (Flexible A B C D a b F p q L M ↔ BoxAt a b p q L M) :=
  ⟨⟨fun g => necessary tree hp hq (soften g),sufficient F tree hp hq hM⟩,
    ⟨necessary tree hp hq,fun g => soften (sufficient F tree hp hq hM g)⟩⟩

theorem capped (F : Type) [Field F] (tree : SquareTree A B C D)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hM : 0 ≤ M)
    {N : ℕ → ℕ} (room : ∀ᶠ n in atTop, Fintype.card L ≤ N n)
    (slow : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Real.logb 2 (N n) ≤ n*ε) :
    Capped A B C D a b F p q L N M ↔ BoxAt a b p q L M := by
  constructor
  · intro h
    apply (operational F tree hp hq hM).2.mp
    intro ε he
    filter_upwards [slow ε he,h ε he] with n hn H
    obtain ⟨J,u,v,r,w,hw,c,g,s⟩ := H
    have j1 : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
    exact ⟨J,u,v,r,w,hw,c,le_trans
      (Real.logb_le_logb_of_le (by norm_num) j1 (by exact_mod_cast g)) hn,s⟩
  · intro h ε he
    filter_upwards [room,sufficient F tree hp hq hM h ε he] with n hn H
    obtain ⟨w,h,c,s⟩ := H
    exact ⟨L,inferInstance,inferInstance,id,w,h,c,hn,s⟩
#print axioms operational
#print axioms capped
end ArcCost
end
