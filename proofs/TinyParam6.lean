import ScalarTiny6
import Lower6
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1900000
variable {m N n : ℕ} {Z c x lam q : ℝ} {h : ℝ → ℝ}

lemma tinyTrial6 (H : Curved6 Z c h) :
    ∃ γ M lam : ℝ, 0 < γ ∧ 0 < M ∧ 0 < lam ∧
      ∀ᶠ m : ℕ in atTop, ∀ q : ℝ, (m:ℝ) ≤ q →
        ∃ F, Trial6 Z h q γ 1 lam F ∧
          ∀ s t : ℝ, 0 ≤ s → s ≤ t →
            F s-F t ≤ M*ridge6 (q*(t-s))*exp (q*(t-h s)) := by
  have hc := H.curvature
  obtain ⟨z,hz,U⟩ := H.upper (c+1) (by linarith)
  let C := c+2
  have hC : c+1 < C := by unfold C; linarith
  let lam := 3*C*(log 2)^2+1
  have hL : 3*C*(log 2)^2 < lam := by unfold lam; linarith
  have hp : 0 < c+1 := by positivity
  obtain ⟨γ,hg,T⟩ := trials6 hp hC hL zero_lt_one H.length z hz U
  obtain ⟨M,hM,r⟩ := ridgeBound6 hp hC hz U
  obtain ⟨B,hB⟩ := eventually_atTop.1 (T.and r)
  refine ⟨γ,M,lam,hg,hM,by unfold lam C; positivity,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop B)] with m hm q hq
  exact ⟨_,hB q (hm.trans hq)⟩

lemma dyadic6 (hx : 0 < x) (hx' : x ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ 1-log x ≤ 2*n ∧ ∀ i ∈ range n, (2:ℝ)^i*x ≤ 1 := by
  have l := log_nonpos hx.le hx'
  have t := log_pos (show (1:ℝ) < 2 by norm_num)
  let y := -log x/log 2
  have hy : 0 ≤ y := div_nonneg (by linarith) t.le
  let n := ⌊y⌋₊+1
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by unfold n; omega)
  refine ⟨n,by unfold n; omega,?_,?_⟩
  · have a : y < (n:ℝ) := by simpa [n] using Nat.lt_floor_add_one y
    have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [(div_lt_iff₀ t).mp a,b,hn]
  · intro i hi
    have le : (i:ℝ) ≤ ⌊y⌋₊ := by
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have it := (le_div_iff₀ t).mp (le.trans (Nat.floor_le hy))
    rw [← log_le_log_iff (by positivity) zero_lt_one,log_mul (by positivity) hx.ne',log_pow,log_one]
    linarith only [it]

lemma penalty6 (hx : 0 < x) (hx' : x ≤ 1) (hm : (0:ℝ) < m)
    (hq : (m:ℝ) ≤ q) (hq' : q*x ≤ 2*m) (hl : 0 < lam) :
    m*(q*(x/m)^2+(lam+1)/q) ≤ 2+lam+1 := by
  have p := hm.trans_le hq
  have h1 : (m:ℝ)*(q*(x/m)^2) ≤ 2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hq' hx.le,
      mul_le_mul_of_nonneg_left hx' hm.le]
  have h2 : (m:ℝ)*((lam+1)/q) ≤ lam+1 := by
    rw [← mul_div_assoc,div_le_iff₀ p,mul_comm]
    gcongr
  linarith only [h1,h2]

#print axioms tinyTrial6
#print axioms dyadic6
#print axioms penalty6
end ArcCost.Endpoint
end
