import Optimum
import TensorCount
import GeometricEntropy
open ArcCost ArcCost.Endpoint Real Filter Topology
noncomputable section
namespace IndependentR4

theorem balancedLinear {p q u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (d : p^2+q^2 ≤ 2*(u^2+v^2)) : p+q ≤ max (2*u+v) (u+2*v) := by
  have h : (p+q)^2 ≤ 4*(u^2+v^2) := by nlinarith [sq_nonneg (p-q)]
  rcases le_total v u with vu|uv
  · apply le_max_of_le_left
    by_contra! hf
    nlinarith [mul_nonneg hv (show 0 ≤ 4*u-3*v by linarith),
      mul_pos (sub_pos.mpr hf) (show 0 < p+q+(2*u+v) by linarith)]
  · apply le_max_of_le_right
    by_contra! hf
    nlinarith [mul_nonneg hu (show 0 ≤ 4*v-3*u by linarith),
      mul_pos (sub_pos.mpr hf) (show 0 < p+q+(u+2*v) by linarith)]

theorem balancedGap {U F J L : Type} [Fintype U] [Nontrivial U] [Field F]
    [Fintype J] [Nonempty J] (A B C D : Unit → U) (tree : SquareTree A B C D)
    (four : Fintype.card U = 4) (v : J → L) (w : L → Unit × Fin 4 → ℕ)
    (hw : ∀ l e, 0 < w l e) {n : ℕ} (hn : 0 < n)
    (sch : Scheme A B C D (fun _ => 1) (fun _ => 1) F n J v w)
    (thin : ∀ l, first (w l) () ≤ n ∨ second (w l) () ≤ n) :
    (n:ℝ)/50 ≤ Real.logb 2 (Fintype.card J) := by
  have h : On 1 1 (√2) (√2) := by
    have h1 := Real.sqrt_nonneg 2
    have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    unfold On
    refine ⟨h1,h1,?_,?_,?_⟩ <;> nlinarith
  obtain ⟨j,hh⟩ := witness F tree J v w hw hn sch (fun _ => √2) (fun _ => √2)
    (by intro i; simpa using h)
  have g := hh (1/5) (by norm_num) ()
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have e : (7:ℝ)/5 ≤ √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have W2 : W (fun _ : Unit => 1) (fun _ => 1) = 2 := by norm_num [W]
  dsimp only at g
  rw [four,W2] at g
  norm_num only [Nat.cast_ofNat] at g
  have e' := mul_le_mul_of_nonneg_right e nn.le
  rcases thin (v j) with h1|h2
  · have u := g.1
    field_simp at u
    nlinarith only [u,h1,e']
  · have u := g.2
    field_simp at u
    nlinarith only [u,h2,e']

def examplePrice : Physical :=
  ⟨7,1,14,1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem match34 : examplePrice.Match 3 4 := by
  apply Physical.fromDemands <;> norm_num [examplePrice]

theorem price99 : examplePrice.C₀=99 ∧ examplePrice.κ=2 := by
  norm_num [examplePrice, Physical.C₀, Physical.κ]

theorem entropy4 : entropy (examplePrice.κ-1) = Real.log 4 := by
  have e := Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)
  rw [price99.2]
  norm_num [entropy] at e ⊢
  linarith

theorem threeBit :
    let E := fun m : ℕ => examplePrice.excess 3 4 m (Fin (8^m))
    Tendsto E atTop (𝓝 0) ∧ Tendsto (fun m => depth (E m)/m) atTop (𝓝 (Real.log 2)) := by
  have rate : Tendsto (fun m : ℕ => Real.log ((8^m:ℕ):ℝ) / m) atTop (𝓝 (Real.log 8)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_left₀ _ (by positivity)]
  have x := examplePrice.phases match34 (fun m => 8^m) (by intro m; positivity) rate
  dsimp only at x ⊢
  rw [entropy4] at x
  have g := x.2.2 (Real.log_lt_log (by norm_num) (by norm_num))
  have eq : Real.log 8 - Real.log 4 = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [eq] at g
  exact g

#print axioms balancedLinear
#print axioms balancedGap
#print axioms match34
#print axioms price99
#print axioms entropy4
#print axioms threeBit
lemma constantRate (k : ℕ) :
    Tendsto (fun m : ℕ => Real.log ((k^m:ℕ):ℝ) / m) atTop (𝓝 (Real.log k)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [Nat.cast_pow,Real.log_pow,mul_div_cancel_left₀ _ (by positivity)]

theorem lowBudgetFailure :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      ∀ (F U : Type) [Field F] [Fintype U] [Nontrivial U] (A B C D : Fin m → U),
        SquareTree A B C D →
        ¬ Flexible A B C D (fun _ => 3) (fun _ => 4) F
             (fun _ => 14) (fun _ => 1) (Fin (2^m)) (m*(99+δ)) := by
  have r := examplePrice.phases match34 (fun m => 2^m) (by intro m; positivity) (constantRate 2)
  dsimp only at r
  rw [entropy4] at r
  obtain ⟨δ,hd,h⟩ := r.1 (Real.log_lt_log (by norm_num) (by norm_num))
  refine ⟨δ,hd,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with m hm hp
  intro F U _ _ _ A B C D tree bad
  have lim := (examplePrice.implementation (L:=Fin (2^m)) match34 hp F tree hd.le).2
  rw [price99.1] at lim
  exact hm.not_ge (lim.mp bad)

theorem criticalBudgetSuccess {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      ∀ (F U : Type) [Field F] [Fintype U] [Nontrivial U] (A B C D : Fin m → U),
        SquareTree A B C D →
        Fixed A B C D (fun _ => 3) (fun _ => 4) F
             (fun _ => 14) (fun _ => 1) (Fin (4^m)) (m*(99+δ)) := by
  have r := examplePrice.phases match34 (fun m => 4^m) (by intro m; positivity) (constantRate 4)
  dsimp only at r
  rw [entropy4] at r
  filter_upwards [(r.2.1 (by norm_num)).eventually_lt_const hd,eventually_gt_atTop 0] with m hm hp
  intro F U _ _ _ A B C D tree
  have lim := (examplePrice.implementation (L:=Fin (4^m)) match34 hp F tree hd.le).1
  rw [price99.1] at lim
  exact lim.mpr hm.le

theorem highBudgetSuccess {v : ℝ} (hv : v < Real.log 2) :
    ∀ᶠ m : ℕ in atTop,
      ∀ (F U : Type) [Field F] [Fintype U] [Nontrivial U] (A B C D : Fin m → U),
        SquareTree A B C D →
        Fixed A B C D (fun _ => 3) (fun _ => 4) F
             (fun _ => 14) (fun _ => 1) (Fin (8^m)) (m*(99+Real.exp (-Real.exp (v*m)))) := by
  have r := threeBit
  dsimp only at r
  filter_upwards [r.2.eventually_const_lt hv,r.1.eventually_lt_const zero_lt_one,
    eventually_gt_atTop 0] with m hm hi hp
  intro F U _ _ _ A B C D tree
  have lim := (examplePrice.implementation (L:=Fin (8^m)) match34 hp F tree
    (show 0 ≤ Endpoint.cap (v*m) from (exp_pos _).le)).1
  rw [price99.1] at lim
  have pos := examplePrice.positive (L:=Fin (8^m)) match34 hp
  have d := Endpoint.cap_anti ((lt_div_iff₀ (show (0:ℝ) < m by exact_mod_cast hp)).mp hm)
  rw [Endpoint.cap_depth pos hi] at d
  exact lim.mpr d.le

#print axioms lowBudgetFailure
#print axioms criticalBudgetSuccess
#print axioms highBudgetSuccess
end IndependentR4
end
