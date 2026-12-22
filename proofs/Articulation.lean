import Select

/-!
Articulation trees of labelled squares. A construction starts with one
vertex, then attaches each injective four-cycle at exactly one old corner.
No choice of distinguished corner in the cyclic order is required.
-/
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1200000

variable {I U : Type}

def corners (A B C D : I → U) (i : I) : Fin 4 → U := ![A i,B i,C i,D i]

/-- The sets record precisely the indices and vertices already constructed. -/
inductive SquareBuild (q : I → Fin 4 → U) : Set I → Set U → Prop
  | root (u : U) : SquareBuild q ∅ {u}
  | attach {s : Set I} {v : Set U} (old : SquareBuild q s v)
      (i : I) (fresh : i ∉ s) (inj : Function.Injective (q i))
      (k : Fin 4) (pin : q i k ∈ v) (onlyOld : ∀ l, q i l ∈ v → l = k) :
      SquareBuild q (insert i s) (v ∪ Set.range (q i))

/-- The complete network has no extra sites. For a nonempty index type,
the first attachment and root together comprise the first square. -/
def SquareTree (A B C D : I → U) : Prop :=
  SquareBuild (corners A B C D) Set.univ Set.univ

namespace SquareBuild
variable {q : I → Fin 4 → U} {s : Set I} {v : Set U}

lemma mem (h : SquareBuild q s v) : ∀ i ∈ s, ∀ l, q i l ∈ v := by
  induction h with
  | root => simp
  | attach old i fresh inj k pin onlyOld ih =>
    intro t ht l
    rcases Set.mem_insert_iff.mp ht with rfl|ht
    · exact Or.inr ⟨l,rfl⟩
    · exact Or.inl (ih t ht l)

lemma constant {X : Type} (h : SquareBuild q s v) (f : U → X)
    (hf : ∀ i k l, f (q i k) = f (q i l)) :
    ∀ u ∈ v, ∀ w ∈ v, f u = f w := by
  induction h with
  | root u =>
    intro x hx y hy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  | @attach s v old i fresh inj k pin onlyOld ih =>
    have eq (x : U) (hx : x ∈ v ∪ Set.range (q i)) : f x = f (q i k) := by
      rcases hx with hx|⟨l,rfl⟩
      · exact ih x hx _ pin
      · exact hf i l k
    intro x hx y hy
    exact (eq x hx).trans (eq y hy).symm

/-- Replace the four corner values, preserving all old values. -/
lemma splice {X : Type} {r : Fin 4 → U} (inj : Function.Injective r)
    {k : Fin 4} (onlyOld : ∀ l, r l ∈ v → l = k) (p : U → X)
    (z : Fin 4 → X) (agree : z k = p (r k)) :
    ∃ g : U → X, (∀ u ∈ v, g u = p u) ∧ ∀ l, g (r l) = z l := by
  classical
  refine ⟨fun u => if u ∈ v then p u else Function.extend r z p u, ?_, ?_⟩
  · intro u hu; simp [hu]
  intro l
  by_cases hl : r l ∈ v
  · simp only [hl, ↓reduceIte]; rw [onlyOld l hl, agree]
  · simp only [hl, ↓reduceIte]; exact inj.extend_apply z p l

/-- Prescribe an arbitrary labelling at one square and keep the others
monochromatic. This works for values in any type. -/
lemma isolate {X : Type} (h : SquareBuild q s v) (t : I) (z : Fin 4 → X) :
    t ∈ s → ∃ f : U → X, (∀ l, f (q t l) = z l) ∧
      ∀ i ∈ s, i ≠ t → ∀ k l, f (q i k) = f (q i l) := by
  induction h with
  | root => simp
  | @attach s v old i fresh inj k pin onlyOld ih =>
    intro ht
    by_cases hit : i = t
    · subst t
      obtain ⟨g,hg,eg⟩ := splice inj onlyOld (fun _ => z k) z rfl
      refine ⟨g,eg,?_⟩
      intro j hj hji l m
      have hm := old.mem j ((Set.mem_insert_iff.mp hj).resolve_left hji)
      exact (hg _ (hm l)).trans (hg _ (hm m)).symm
    · have ts := (Set.mem_insert_iff.mp ht).resolve_left (Ne.symm hit)
      obtain ⟨p,hp,other⟩ := ih ts
      obtain ⟨g,hg,eg⟩ := splice inj onlyOld p (fun _ => p (q i k)) rfl
      refine ⟨g,fun l => (hg _ (old.mem t ts l)).trans (hp l),?_⟩
      intro j hj hjt l m
      rcases Set.mem_insert_iff.mp hj with rfl|hj
      · exact (eg l).trans (eg m).symm
      · rw [hg _ (old.mem j hj l),hg _ (old.mem j hj m),other j hj hjt l m]

/-- Arbitrary unit-circle templates on all squares glue up to independent
rotations. No future attachment alters a previously placed vertex. -/
lemma rotate (h : SquareBuild q s v) (z : I → Fin 4 → ℂ)
    (hz : ∀ i l, ‖z i l‖ = 1) :
    ∃ p : U → ℂ, (∀ u ∈ v, ‖p u‖ = 1) ∧ ∀ i ∈ s,
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ l, p (q i l) = c * z i l := by
  induction h with
  | root u => exact ⟨fun _ => 1,by simp,by simp⟩
  | @attach s v old i fresh inj k pin onlyOld ih =>
    obtain ⟨p,hp,ep⟩ := ih
    let c := p (q i k) / z i k
    have hc : ‖c‖ = 1 := by unfold c; rw [norm_div,hp _ pin,hz,div_one]
    have hn : z i k ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    obtain ⟨g,hg,eg⟩ := splice inj onlyOld p (fun l => c * z i l) (div_mul_cancel₀ _ hn)
    refine ⟨g,?_,?_⟩
    · intro x hx
      rcases hx with hx|⟨l,rfl⟩
      · rw [hg _ hx,hp _ hx]
      · rw [eg,norm_mul,hc,hz,one_mul]
    intro j hj
    rcases Set.mem_insert_iff.mp hj with rfl|hj
    · exact ⟨c,hc,eg⟩
    · obtain ⟨d,hd,ed⟩ := ep j hj
      exact ⟨d,hd,fun l => (hg _ (old.mem j hj l)).trans (ed l)⟩

end SquareBuild

variable {A B C D : I → U}

theorem SquareTree.connected (h : SquareTree A B C D) : Connected A B C D := by
  intro f hf u v
  have same (i : I) (k : Fin 4) : f (corners A B C D i k) = f (A i) := by
    obtain ⟨ab,cd,bc,da⟩ := hf i
    fin_cases k
    · rfl
    · exact ab.symm
    · exact cd.trans da
    · exact da
  exact SquareBuild.constant h f (fun i k l => (same i k).trans (same i l).symm)
    u (Set.mem_univ _) v (Set.mem_univ _)

theorem SquareTree.cut (h : SquareTree A B C D) (i : I) (j : Bool) :
    ∃ f : U → Bool, f (A i) = true ∧ f (C i) = false ∧ f (B i) = j ∧ f (D i) = (!j) ∧
    ∀ k, k ≠ i → f (A k) = f (B k) ∧ f (B k) = f (C k) ∧ f (C k) = f (D k) := by
  obtain ⟨f,hit,other⟩ := SquareBuild.isolate h i ![true,j,false,!j] (Set.mem_univ _)
  refine ⟨f,hit 0,hit 2,hit 1,hit 3,?_⟩
  intro k hk
  have e := other k (Set.mem_univ _) hk
  exact ⟨e 0 1,e 1 2,e 2 3⟩

/-- Local solution without dividing by a zero weight. The arc inequalities
force the cosine equation to vanish identically in that case. -/
lemma arcDirection {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : On a b x y) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖a • (1:ℂ) - b • z‖ = x ∧ ‖a • (1:ℂ) + b • z‖ = y := by
  obtain ⟨hx,hy,hux,huy,hs⟩ := h
  have lo : -(2*a*b) ≤ y^2-a^2-b^2 := by
    linarith only [hs,pow_le_pow_left₀ hx hux 2]
  have hi : y^2-a^2-b^2 ≤ 2*a*b := by
    linarith only [pow_le_pow_left₀ hy huy 2]
  obtain ⟨c,hc,ec⟩ : ∃ c : ℝ, |c| ≤ 1 ∧ 2*a*b*c = y^2-a^2-b^2 := by
    rcases (show 0 ≤ 2*a*b by positivity).eq_or_lt with e|e
    · exact ⟨0,by norm_num,by linarith only [lo,hi,e]⟩
    refine ⟨(y^2-a^2-b^2)/(2*a*b),abs_le.mpr ⟨?_,?_⟩,mul_div_cancel₀ _ e.ne'⟩
    · exact (le_div_iff₀ e).mpr (by linarith only [lo])
    · exact (div_le_iff₀ e).mpr (by linarith only [hi])
  have hsq : c^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg c) hc 2
  let d := Real.sqrt (1-c^2)
  have ed : d^2 = 1-c^2 := Real.sq_sqrt (sub_nonneg.mpr hsq)
  have eb := congrArg (fun t : ℝ => b^2*t) ed
  let z : ℂ := ⟨c,d⟩
  refine ⟨z,(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_,
    (sq_eq_sq₀ (norm_nonneg _) hx).mp ?_,(sq_eq_sq₀ (norm_nonneg _) hy).mp ?_⟩
  · rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    change c*c + d*d = (1 : ℝ)^2
    linarith only [ed]
  · simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.smul_re,Complex.smul_im,Complex.one_re,Complex.one_im,
      smul_eq_mul,z]
    linarith only [ec,hs,eb]
  · simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.smul_re,Complex.smul_im,Complex.one_re,Complex.one_im,
      smul_eq_mul,z]
    linarith only [ec,eb]

/-- One placement realizes the prescribed pair of norms for every square. -/
theorem SquareTree.placeReal (h : SquareTree A B C D) (a b x y : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hon : ∀ i, On (a i) (b i) (x i) (y i)) :
    ∃ p : U → ℂ, (∀ u, ‖p u‖ = 1) ∧ ∀ i,
      p (C i) = -p (A i) ∧ p (D i) = -p (B i) ∧
      ‖a i • p (A i) - b i • p (B i)‖ = x i ∧
      ‖a i • p (A i) + b i • p (B i)‖ = y i := by
  choose z hz ex ey using fun i => arcDirection (ha i) (hb i) (hon i)
  let w : I → Fin 4 → ℂ := fun i => ![1,z i,-1,-z i]
  have hw (i : I) (l : Fin 4) : ‖w i l‖ = 1 := by
    fin_cases l <;> simp [w,hz]
  obtain ⟨p,hp,ep⟩ := SquareBuild.rotate h w hw
  refine ⟨p,fun u => hp u (Set.mem_univ _),?_⟩
  intro i
  obtain ⟨c,hc,ec⟩ := ep i (Set.mem_univ _)
  have pa : p (A i) = c * 1 := ec 0
  have pb : p (B i) = c * z i := ec 1
  have pc : p (C i) = c * (-1) := ec 2
  have pd : p (D i) = c * (-z i) := ec 3
  rw [pa,pb,pc,pd,mul_neg,mul_neg]
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [← mul_smul_comm,← mul_smul_comm,← mul_sub,norm_mul,hc,one_mul,ex]
  · rw [← mul_smul_comm,← mul_smul_comm,← mul_add,norm_mul,hc,one_mul,ey]

theorem SquareTree.place (h : SquareTree A B C D) (a b : I → ℕ) (x y : I → ℝ)
    (hon : ∀ i, On (a i) (b i) (x i) (y i)) :
    ∃ p : U → ℂ, (∀ u, ‖p u‖ = 1) ∧ ∀ i,
      p (C i) = -p (A i) ∧ p (D i) = -p (B i) ∧
      ‖(a i : ℝ) • p (A i) - (b i : ℝ) • p (B i)‖ = x i ∧
      ‖(a i : ℝ) • p (A i) + (b i : ℝ) • p (B i)‖ = y i :=
  h.placeReal (fun i => a i) (fun i => b i) x y
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) hon

#print axioms SquareTree.connected
#print axioms SquareTree.cut
#print axioms SquareTree.placeReal
#print axioms SquareTree.place

end ArcCost
end
