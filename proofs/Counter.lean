import Operational
import OAI.LinearAlgebra.SpectralBooks.WireWidthClass

/-! A split of side capacities whose two totals cover the demand arc
but whose exact coefficient sums require exponentially many terms. -/

open OAI.LinearAlgebra.SpectralBooks SiteTensor Finset Filter
open scoped Classical NNReal
noncomputable section
namespace ArcCost.Counter
set_option maxHeartbeats 1800000

variable {U E : Type} [Fintype U] [Nonempty U] [Fintype E]
  (s : U → Prop) [DecidablePred s] [Nonempty {u // s u}] [Nonempty {u // ¬ s u}]
  (F : Type) [Field F]

/-- Across a proper cut each crossing edge contributes its full dimension. -/
theorem cut_net (G : PortGraph U E) (h : ∀ e, G.tail e ≠ G.head e) (k : E → ℕ) :
    (cutSpectrum.{0} s F).val (ofRaw (net G F (fun e => 2 ^ k e))) =
      ∏ e, if s (G.tail e) ↔ s (G.head e) then 1 else (2 : ℝ≥0) ^ k e := by
  have bitValue (a b : U) (hab : a ≠ b) :
      (cutSpectrum.{0} s F).val (cl (bit F a b)) =
        if s a ↔ s b then 1 else (2 : ℝ≥0) := by
    let e : Crossing.Wire U := ⟨a,b,hab,1⟩
    have he : cl (bit F a b) = ofRaw (e.raw F) :=
      (Crossing.Wire.ofRaw_binary_eq_group_diagonal F e).symm
    rw [he, Crossing.Wire.cutSpectrum_raw]
    simp [e]
  rw [netBits]
  change normalizedSpectrum.toRingHom (cutSpectrum.{0} s F)
    (∏ e, cl (bit F (G.tail e) (G.head e)) ^ k e) = _
  rw [map_prod]
  apply prod_congr rfl
  intro e _
  rw [map_pow]
  change (cutSpectrum.{0} s F).val (cl (bit F (G.tail e) (G.head e))) ^ k e = _
  rw [bitValue _ _ (h e)]
  split <;> simp

/-- Ordinary sums of images satisfy the sum of their source cut ranks. -/
theorem sum_cut {J : Type} [Fintype J] (T : Raw.{0} U F) (S : J → Raw.{0} U F)
    (Z : J → (∀ u, T.Leg u) → F)
    (he : T.coeff = ∑ j, Z j)
    (hr : ∀ j, ofRaw {T with coeff := Z j} ≤ ofRaw (S j)) :
    (cutSpectrum.{0} s F).val (ofRaw T) ≤ ∑ j, (cutSpectrum.{0} s F).val (ofRaw (S j)) := by
  have h := ordinary_sum_value_le (cutSpectrum.{0} s F) Z
  rw [← he] at h
  exact h.trans (sum_le_sum fun j _ => (cutSpectrum.{0} s F).2.2.2.2.2 _ _ (hr j))

/-- A coefficient formula without tensor classes. Every term can choose a
different matrix at every site, even when its source profile is repeated. -/
def ExactMaps {V K J : Type} [Fintype V] [Field K] [Fintype J]
    (T : Raw.{0} V K) (S : J → Raw.{0} V K) : Prop :=
  ∃ M : ∀ j v, T.Leg v → (S j).Leg v → K, ∀ x,
    T.coeff x = ∑ j, ∑ y, (S j).coeff y * ∏ v, M j v (x v) (y v)

/-- Expand the actual Portal condition into ordinary sums of products of
matrix entries and source coefficients. This holds on any site system. -/
theorem scheme_iff_maps {V I J L : Type} [Fintype V] [Fintype I] [Fintype J]
    (A B C D : I → V) (a b : I → ℕ) (n : ℕ) (v : J → L)
    (w : L → I × Fin 4 → ℕ) :
    Scheme A B C D a b F n J v w ↔
      ExactMaps (net (diagonals A B C D) F (demand a b n))
        (fun j => net (sides A B C D) F (w (v j))) := by
  let T := net (diagonals A B C D) F (demand a b n)
  let S := fun j => net (sides A B C D) F (w (v j))
  constructor
  · rintro ⟨Z,he,hr⟩
    have images : ∀ j, Crossing.IsRestriction (Z j) (S j).coeff := hr
    unfold Crossing.IsRestriction at images
    choose M hm using images
    refine ⟨M,fun x => ?_⟩
    rw [he,Finset.sum_apply]
    exact sum_congr rfl fun j _ => hm j x
  · rintro ⟨M,he⟩
    refine ⟨fun j (x : ∀ i, T.Leg i) => ∑ y, (S j).coeff y * ∏ i, M j i (x i) (y i),
      ?_,fun j => ⟨M j,fun _ => rfl⟩⟩
    funext x
    rw [Finset.sum_apply]
    exact he x

def A (_ : Unit) : Fin 4 := 0
def B (_ : Unit) : Fin 4 := 1
def C (_ : Unit) : Fin 4 := 2
def D (_ : Unit) : Fin 4 := 3
def a (_ : Unit) : ℕ := 3
def b (_ : Unit) : ℕ := 4
def p (_ : Unit) : ℝ := 14
def q (_ : Unit) : ℝ := 1

theorem tree : SquareTree A B C D := by
  have h : corners A B C D () = id := by
    funext i
    fin_cases i <;> rfl
  have base : SquareBuild (corners A B C D) ∅ {0} := .root 0
  have t := SquareBuild.attach base () (by simp) (h.symm ▸ Function.injective_id) 0
    (by simp [h]) (fun j hj => by simpa [h] using hj)
  have all : insert () (∅ : Set Unit) = Set.univ := by ext i; simp
  rw [all,h,Set.range_id,Set.union_univ] at t
  exact t

def atD (u : Fin 4) := u = 3
instance : Nonempty {u // atD u} := ⟨⟨3,rfl⟩⟩
instance : Nonempty {u // ¬ atD u} := ⟨⟨0,by simp [atD]⟩⟩

def bits (n : ℕ) (e : Unit × Fin 4) : ℕ := ![7*n,0,7*n,0] e.2
def prescribed (n : ℕ) (_ : Unit) (e : Unit × Fin 4) : ℕ := 2 ^ bits n e

theorem target_cut (n : ℕ) :
    (cutSpectrum.{0} atD F).val (ofRaw (net (diagonals A B C D) F (demand a b n))) =
      (2 : ℝ≥0) ^ (4*n) := by
  unfold demand
  rw [cut_net atD F _ (by decide)]
  rw [Fintype.prod_prod_type]
  simp [diagonals,atD,A,B,C,D,b,Nat.mul_comm]

theorem source_cut (n : ℕ) (l : Unit) :
    (cutSpectrum.{0} atD F).val (ofRaw (net (sides A B C D) F (prescribed n l))) = 1 := by
  unfold prescribed
  rw [cut_net atD F _ (by decide)]
  rw [Fintype.prod_prod_type]
  simp [Fin.prod_univ_four,sides,atD,A,B,C,D,bits]

/-- No choice of local maps or assignment of terms to the prescribed
profile can evade the exact rank lower bound. -/
theorem term_bound (n : ℕ) {J : Type} [Fintype J] (v : J → Unit)
    (h : Scheme A B C D a b F n J v (prescribed n)) :
    2 ^ (4*n) ≤ Fintype.card J := by
  obtain ⟨Z,he,hr⟩ := h
  have w := sum_cut atD F (net (diagonals A B C D) F (demand a b n))
    (fun j => net (sides A B C D) F (prescribed n (v j))) Z he hr
  simp only [target_cut,source_cut,sum_const,card_univ,nsmul_eq_mul,mul_one] at w
  exact_mod_cast w

theorem no_slow {n : ℕ} (hn : 0 < n) {J : Type} [Fintype J] (v : J → Unit)
    (hs : Real.logb 2 (Fintype.card J) ≤ (n : ℝ)) :
    ¬ Scheme A B C D a b F n J v (prescribed n) := by
  intro h
  have hc : (((2 ^ (4*n) : ℕ) : ℝ)) ≤ Fintype.card J := by
    exact_mod_cast term_bound F n v h
  have hv := (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hc).trans hs
  rw [logbits] at hv
  push_cast at hv
  linarith only [hv, (by exact_mod_cast hn : (0:ℝ) < n)]

/-- The obstruction stated directly for local matrices in the coefficient basis. -/
theorem maps_bound (n : ℕ) {J : Type} [Fintype J] (v : J → Unit)
    (h : ExactMaps (net (diagonals A B C D) F (demand a b n))
      (fun j => net (sides A B C D) F (prescribed n (v j)))) :
    2 ^ (4*n) ≤ Fintype.card J :=
  term_bound F n v ((scheme_iff_maps F A B C D a b n v (prescribed n)).mpr h)

theorem no_single {n : ℕ} (hn : 0 < n) :
    ¬ Scheme A B C D a b F n Unit id (prescribed n) := by
  apply no_slow F hn
  simp

theorem positive (n : ℕ) (l : Unit) (e : Unit × Fin 4) : 0 < prescribed n l e := by
  unfold prescribed
  positivity

theorem totals (n : ℕ) (l i : Unit) :
    first (prescribed n l) i = 7*(n:ℝ) ∧ second (prescribed n l) i = 7*(n:ℝ) := by
  simp only [first,second,wt,prescribed,logbits]
  norm_num [bits]

theorem cost (n : ℕ) (l : Unit) : pay p q (prescribed n l) = n * (105:ℝ) := by
  unfold pay priceBox
  simp [p,q,fun i => (totals n l i).1,fun i => (totals n l i).2]
  ring

theorem covers {n : ℕ} (hn : 0 < n) :
    Cover a b (fun l i => first (prescribed n l) i / n)
      (fun l i => second (prescribed n l) i / n) := by
  intro x y h
  refine ⟨(),fun i => ?_⟩
  have he : (n:ℝ) ≠ 0 := by positivity
  dsimp only
  rw [(totals n () i).1,(totals n () i).2,mul_div_cancel_right₀ _ he]
  constructor
  · have h₁ := (h i).2.2.1
    norm_num [a,b] at h₁
    exact h₁
  · have h₂ := (h i).2.2.2.1
    norm_num [a,b] at h₂
    exact h₂

theorem budget : BoxAt a b p q Unit 105 := by
  refine ⟨fun _ _ => 7,fun _ _ => 7,?_,by intros; norm_num,by intros; norm_num,?_⟩
  · intro x y h
    refine ⟨(),fun i => ?_⟩
    constructor
    · have h₁ := (h i).2.2.1
      norm_num [a,b] at h₁
      exact h₁
    · have h₂ := (h i).2.2.2.1
      norm_num [a,b] at h₂
      exact h₂
  · intro l
    norm_num [priceBox,p,q]

/-- Fixing the profiles before the tolerance and block length tests
is a stronger requirement than the existential one in Flexible. -/
def PrescribedFlexible (M : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (v : J → Unit),
      (∀ l e, 0 < prescribed n l e) ∧
      (∀ l, pay p q (prescribed n l) ≤ n*(M+ε)) ∧
      Real.logb 2 (Fintype.card J) ≤ n*ε ∧
      Scheme A B C D a b F n J v (prescribed n)

theorem impossible (M : ℝ) : ¬ PrescribedFlexible F M := by
  intro h
  obtain ⟨n,hn,J,_,_,v,_,_,hs,sch⟩ :=
    ((eventually_gt_atTop (0:ℕ)).and (h 1 one_pos)).exists
  rw [mul_one] at hs
  exact no_slow F hn v hs sch

/-- The operational theorem at the same data and peak budget is valid.
Only imposing the particular side dimensions breaks the conclusion. -/
theorem counterexample :
    SquareTree A B C D ∧ BoxAt a b p q Unit 105 ∧
    Fixed A B C D a b F p q Unit 105 ∧ Flexible A B C D a b F p q Unit 105 ∧
    (∀ n : ℕ, 0 < n →
      (∀ l e, 0 < prescribed n l e) ∧
      (∀ l, pay p q (prescribed n l) = n * (105:ℝ)) ∧
      Cover a b (fun l i => first (prescribed n l) i / n)
        (fun l i => second (prescribed n l) i / n)) ∧
    ¬ PrescribedFlexible F 105 := by
  have op := operational (L:=Unit) (p:=p) (q:=q) (a:=a) (b:=b) (M:=105) F tree
    (fun _ => by norm_num [p]) (fun _ => by norm_num [q]) (by norm_num)
  exact ⟨tree,budget,op.1.mpr budget,op.2.mpr budget,
    fun n hn => ⟨positive n,cost n,covers hn⟩,impossible F 105⟩

#print axioms scheme_iff_maps
#print axioms maps_bound
#print axioms no_single
#print axioms term_bound
#print axioms no_slow
#print axioms counterexample
end ArcCost.Counter
end
