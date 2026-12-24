import Operational
open Finset Filter Real
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1300000
variable {I U L : Type} [Fintype I] [Fintype U] [Nontrivial U] [Fintype L] [Nonempty L]
  {a b : I → ℕ} {p q : I → ℝ} {A B C D : I → U}

def optimum (a b : I → ℕ) (p q : I → ℝ) (L : Type) : ℝ :=
  sInf {M | BoxAt a b p q L M}

omit [Fintype L] [Nonempty L] in
lemma boxMono {M K : ℝ} (h : BoxAt a b p q L M) (e : M ≤ K) : BoxAt a b p q L K := by
  obtain ⟨X,Y,h,u,v,c⟩ := h
  exact ⟨X,Y,h,u,v,fun l => (c l).trans e⟩

theorem leastBox (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    IsLeast {M | BoxAt a b p q L M} (optimum a b p q L) ∧ 0 ≤ optimum a b p q L := by
  let S := {M | BoxAt a b p q L M}
  let P (i : I) := (a i:ℝ)+b i
  have ne : S.Nonempty := by
    exact ⟨priceBox p q P P,fun _ => P,fun _ => P,fun x y h =>
      ⟨Classical.arbitrary L,fun i => ⟨(h i).2.2.1,(h i).2.2.2.1⟩⟩,
      fun _ _ => by unfold P; positivity,fun _ _ => by unfold P; positivity,fun _ => le_rfl⟩
  have low : 0 ∈ lowerBounds S := by
    rintro z ⟨X,Y,_,u,v,c⟩
    let l := Classical.arbitrary L
    exact le_trans (sum_nonneg (fun i _ => add_nonneg (mul_nonneg (hp i) (u l i))
      (mul_nonneg (hq i) (v l i)))) (c l)
  have hit : BoxAt a b p q L (optimum a b p q L) := by
    apply closedBudget hp hq
    intro ε he
    obtain ⟨x,hx,lt⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf S) he)
    exact boxMono hx lt.le
  exact ⟨⟨hit,fun _ h => csInf_le ⟨0,low⟩ h⟩,low hit⟩

theorem exactMinimum (F : Type) [Field F] (tree : SquareTree A B C D)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) {M : ℝ} (hM : 0 ≤ M)
    {N : ℕ → ℕ} (room : ∀ᶠ n in atTop, Fintype.card L ≤ N n)
    (slow : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Real.logb 2 (N n) ≤ n*ε) :
    (Fixed A B C D a b F p q L M ↔ optimum a b p q L ≤ M) ∧
    (Flexible A B C D a b F p q L M ↔ optimum a b p q L ≤ M) ∧
    (Capped A B C D a b F p q L N M ↔ optimum a b p q L ≤ M) := by
  have u := (leastBox (a:=a) (b:=b) (L:=L) hp hq).1
  have e : BoxAt a b p q L M ↔ optimum a b p q L ≤ M :=
    ⟨fun g => u.2 g,boxMono u.1⟩
  have h := operational (a:=a) (b:=b) (L:=L) F tree hp hq hM
  exact ⟨h.1.trans e,h.2.trans e,(capped F tree hp hq hM room slow).trans e⟩

omit [Fintype L] [Nonempty L] in
theorem witness (F : Type) [Field F] (tree : SquareTree A B C D)
    (J : Type) [Fintype J] [Nonempty J] (v : J → L) (w : L → I × Fin 4 → ℕ)
    (hw : ∀ l e, 0 < w l e) {n : ℕ} (hn : 0 < n)
    (sch : Scheme A B C D a b F n J v w)
    (x y : I → ℝ) (h : ∀ i, On (a i) (b i) (x i) (y i)) :
    ∃ j, ∀ t : ℝ, 0 < t → ∀ i,
      let δ := t*W a b/2 + (Fintype.card U:ℝ)*Real.logb 2 (Fintype.card J)/(2*n*t)
      x i ≤ first (w (v j)) i/n+δ ∧ y i ≤ second (w (v j)) i/n+δ := by
  have geom := treeGeometry A B C D a b tree
  obtain ⟨p,P⟩ := geom.2 x y h
  have ha : ∀ e, p ((diagonals A B C D).head e) = -p ((diagonals A B C D).tail e) := by
    rintro ⟨i,j⟩; cases j
    · exact (P.2 i).1
    · exact (P.2 i).2.1
  obtain ⟨c,hc,cu,g⟩ := planewitness F p P.1 _ (sides A B C D) ha
  obtain ⟨j,H⟩ := g (demand a b n) (w ∘ v) (fun i => by unfold demand; positivity)
    (fun j => hw (v j)) sch
  refine ⟨j,fun t ht i => ?_⟩
  intro δ
  have both (r : Bool) :
      (if r then y i else x i) ≤
        (if r then second (w (v j)) i else first (w (v j)) i)/n+δ := by
    obtain ⟨f,m⟩ := geom.1 i r
    have l := H f t ht
    rw [cutDrift A B C D a b P n m,cutSides A B C D _ m,totalDemand] at l
    have u : 0 ≤ Real.logb 2 (Fintype.card J) := Real.logb_nonneg (by norm_num)
      (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J))
    have nn : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold δ
    simp only [Function.comp_apply] at l
    field_simp at l ⊢
    linarith only [l,mul_le_mul_of_nonneg_right cu u]
  exact ⟨both false,both true⟩

#print axioms leastBox
#print axioms exactMinimum
#print axioms witness
end ArcCost
end
