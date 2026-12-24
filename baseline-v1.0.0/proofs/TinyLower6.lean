import TinyParam6
import TinyPressure6
import RidgeSum6
import U6Small
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 2200000
variable {m N n : ℕ} {L : Type} [Fintype L] {Z c x lam γ M K : ℝ} {h : ℝ → ℝ}

def band6 (m i : ℕ) (j : Fin N) := price6 1 1 (2^i*m) j

lemma ridgeBudget6 (hm : (0:ℝ) < m) (hK : 0 < K) (s t : Vec m)
    (i₀ : Fin m) (hw : 0 ≤ t i₀-s i₀)
    (dense : ∀ v : ℝ, 0 < v → ∑ j : Fin N, exp (-γ*stress s t (price6 1 1 v j)) ≤ K) :
    ∑ i ∈ range n, ∑ k : Fin N, ridge6 (band6 m i k*(t i₀-s i₀))*
      exp (-γ*stress s t (band6 m i k)) ≤ 4*(2*K) := by
  let w := t i₀-s i₀
  have hw' : 0 ≤ m*w := mul_nonneg hm.le hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ridgeSum6 hw' n)
    (show 0 ≤ 2*K by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  let v := (2:ℝ)^i*m
  have hv : 0 < v := by unfold v; positivity
  rw [← mul_assoc ((2:ℝ)^i) (m:ℝ) w,
    show ridge6 (v*w)*(2*K)=2*ridge6 (v*w)*K by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (dense v hv)
    (mul_nonneg (by norm_num) (ridge6_nonneg (mul_nonneg hv.le hw))))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  obtain ⟨a,b⟩ := bounds6 (b:=1) zero_lt_one hv j
  rw [one_mul] at a
  rw [one_add_one_eq_two] at b
  exact mul_le_mul_of_nonneg_right (ridgeScale6 hw hv a b) (exp_pos _).le

lemma dyadicPressure6 (C : Cover m L Z ((x/m)^2) h) (hz : 0 < Z) (hm : 0 < m)
    (hx : 0 < x) (hx' : x ≤ 1) (hl : 0 < lam) (hg : 0 < γ) (hM : 0 < M) (hK : 0 < K)
    (hb : ∀ i ∈ range n, (2:ℝ)^i*x ≤ 1)
    (dense : ∀ v : ℝ, 0 < v → ∀ s t : Vec m, ∑ j : Fin N,
      exp (-γ*stress s t (price6 1 1 v j)) ≤ K)
    (tr : ∀ q : ℝ, (m:ℝ) ≤ q → ∃ F, Trial6 Z h q γ 1 lam F ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → F s-F t ≤ M*ridge6 (q*(t-s))*exp (q*(t-h s))) :
    n*(N*exp (m*log 4-(2+lam+1))) ≤
      (4*M*exp γ)*(Fintype.card L*(4*(2*K))) := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  let i₀ : Fin m := ⟨0,hm⟩
  let S (j : L) (i : ℕ) (k : Fin N) :=
    ridge6 (band6 m i k*(C.hi j i₀-C.lo j i₀))*exp (-γ*stress (C.lo j) (C.hi j) (band6 m i k))
  have e (i : ℕ) (hi : i ∈ range n) (k : Fin N) :
      exp (m*log 4-(2+lam+1)) ≤ (4*M*exp γ) * ∑ j, S j i k := by
    have hv : 0 < (2:ℝ)^i*m := by positivity
    obtain ⟨a,b⟩ := bounds6 (b:=1) zero_lt_one hv k
    have bot : (m:ℝ) ≤ band6 m i k := by
      apply le_trans _ a
      rw [one_mul]
      exact le_mul_of_one_le_left mp.le (one_le_pow₀ (by norm_num))
    have top : band6 m i k*x ≤ 2*m := by
      unfold band6
      linarith only [mul_le_mul_of_nonneg_right b hx.le,
        mul_le_mul_of_nonneg_right (hb i hi) mp.le]
    obtain ⟨F,T,R⟩ := tr _ bot
    exact (exp_le_exp.mpr (sub_le_sub_left (penalty6 hx hx' mp bot top hl) _)).trans
      (pressureRidge6 C hz T hM R zero_lt_one hg i₀)

  have each (j : L) : ∑ i ∈ range n, ∑ k, S j i k ≤ 4*(2*K) :=
    ridgeBudget6 mp hK _ _ i₀ (sub_nonneg.mpr (C.valid j i₀).2)
      (fun v hv => dense v hv _ _)
  have t := calc
    ∑ _ ∈ range n, ∑ _ : Fin N, exp (m*log 4-(2+lam+1)) ≤
        ∑ i ∈ range n, ∑ k : Fin N, (4*M*exp γ)*∑ j, S j i k :=
          sum_le_sum (fun i hi => sum_le_sum (fun k _ => e i hi k))
    _ = (4*M*exp γ)*∑ j, ∑ i ∈ range n, ∑ k, S j i k := by
      simp_rw [← mul_sum]
      congr 1
      rw [sum_comm (s:=univ) (t:=range n)]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ (4*M*exp γ)*∑ _ : L, 4*(2*K) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => each j)) (by positivity)
  simpa only [sum_const,card_range,card_univ,Fintype.card_fin,nsmul_eq_mul] using t
#print axioms dyadicPressure6
end ArcCost.Endpoint
end
