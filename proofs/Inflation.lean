import Localized
open OAI.LinearAlgebra.SpectralBooks SiteTensor Finset
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1800000
open scoped Classical
variable {I U L : Type} [Fintype I] [Fintype U] [Nonempty U] [Fintype L]
  (A B C D : I → U) (a b : I → ℕ)

def Geometry : Prop :=
  (∀ i j, ∃ f, Marks A B C D i j f) ∧
  ∀ x y, (∀ i, On (a i) (b i) (x i) (y i)) → ∃ p, Fits A B C D a b x y p

def inflated (x : L → I → ℝ) (n : ℕ) (δ : ℝ) (l : L) (i : I) := x l i/n+δ

lemma margin {x y c T V t : ℝ} {n J : ℕ}
    (hp : 0 < n) (ht : 0 < t) (hc : 0 ≤ c) (hu : c ≤ V)
    (hj : Real.logb 2 J ≤ n*t^2)
    (hb : 2*(n:ℝ)*x ≤ 2*y+t*((n:ℝ)*T)+c*Real.logb 2 J/t) :
    x ≤ y/n+t*(T+V)/2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast hp
  have h : c*Real.logb 2 J/t ≤ n*t*V := by
    apply (div_le_iff₀ ht).mpr
    linarith only [mul_le_mul_of_nonneg_left hj hc,
      mul_le_mul_of_nonneg_left hu (show 0 ≤ n*t^2 by positivity)]
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add,mul_div_cancel₀ _ hn.ne']
  linarith only [hb,h]

omit [Fintype L] in
theorem inflatedCover (F : Type) [Field F] (geom : Geometry A B C D a b)
    (J : Type) [Fintype J] [Nonempty J] (v : J → L) (w : L → I × Fin 4 → ℕ)
    (hw : ∀ l e, 0 < w l e) {n : ℕ} (hn : 0 < n)
    (sch : Scheme A B C D a b F n J v w)
    {t : ℝ} (ht : 0 < t) (hj : Real.logb 2 (Fintype.card J) ≤ n*t^2) :
    let δ := t*(W a b + Fintype.card U)/2
    Cover a b (inflated (first ∘ w) n δ) (inflated (second ∘ w) n δ) := by
  intro δ x y h
  obtain ⟨p,P⟩ := geom.2 x y h
  have ha : ∀ e, p ((diagonals A B C D).head e) = -p ((diagonals A B C D).tail e) := by
    rintro ⟨i,j⟩; cases j
    · exact (P.2 i).1
    · exact (P.2 i).2.1
  obtain ⟨c,hc,cu,g⟩ := planewitness F p P.1 _ (sides A B C D) ha
  obtain ⟨j,H⟩ := g (demand a b n) (w ∘ v) (fun i => by unfold demand; positivity)
    (fun j => hw (v j)) sch
  refine ⟨v j,fun i => ?_⟩
  have both (r : Bool) :
      (if r then y i else x i) ≤
        (if r then second (w (v j)) i else first (w (v j)) i)/n+δ := by
    obtain ⟨f,m⟩ := geom.1 i r
    have l := H f t ht
    rw [cutDrift A B C D a b P n m,cutSides A B C D _ m,totalDemand] at l
    exact margin hn ht hc cu hj l
  exact ⟨both false,both true⟩

omit [Fintype L] in
lemma priceInflation (p q : I → ℝ) (w : L → I × Fin 4 → ℕ) (n : ℕ) (δ : ℝ) (l : L) :
    priceBox p q (inflated (first ∘ w) n δ l) (inflated (second ∘ w) n δ l)
      = pay p q (w l)/n + δ*mass p q := by
  unfold pay priceBox inflated mass
  rw [Finset.sum_div,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [Function.comp_apply]; ring

#print axioms inflatedCover
end ArcCost
end
