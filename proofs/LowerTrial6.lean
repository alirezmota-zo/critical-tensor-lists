import LowerGrid6
import Scalar6
/-! Clipped trials and the finite multiple-price lower bound. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1600000
variable {m N : ℕ} {L : Type} [Fintype L] {Z γ a b v β lam c C x K : ℝ} {h : ℝ → ℝ}

lemma start6 {A : ℝ} (ha : 0 < A) (hl : A < lam) :
    ∀ᶠ q : ℝ in atTop, exp (-lam/q) ≤ 1-A/q := by
  have la := ha.trans hl
  have dl := sub_pos.mpr hl
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (lam*A/(lam-A))] with q hq h
  have p := ha.trans_le hq
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have pos : 0 ≤ 1-A/q := sub_nonneg.mpr ((div_le_one p).mpr hq)
  have est : 1 ≤ (lam/q+1)*(1-A/q) := by
    field_simp
    linarith only [(div_le_iff₀ dl).mp h]
  rw [mul_comm (1-A/q)]
  exact est.trans (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) pos)

lemma trials6 (hc : 0 < c) (hC : c < C) (hl : 3*C*(log 2)^2 < lam)
    (he : 0 < β) (hz : 0 < Z) (z : ℝ) (hz' : 0 < z)
    (hh : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ q : ℝ in atTop, Trial6 Z h q γ β lam (tail6 C q) := by
  obtain ⟨γ,hg,cell⟩ := scalar6 hc hC hz' hh he
  have hp := hc.trans hC
  have hu := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ha : 0 < 3*C*(log 2)^2 := by positivity
  refine ⟨γ,hg,?_⟩
  filter_upwards [cell,eventually_ge_atTop (3*C*(log 2)^2),start6 ha hl,
    eventually_ge_atTop (1/(C*Z^2))] with q hcell hq hs hstop
  have p := ha.trans_le hq
  refine ⟨p,tail6_anti hp p,(tail6_cont C q).continuousOn,tail6_stop hp p hz ?_,?_,hcell⟩
  · linarith only [(div_le_iff₀ (by positivity : 0 < C*Z^2)).mp hstop]
  · rwa [tail6_zero p hq]

lemma manyPrices6 (Cvr : Cover m L Z ((x/m)^2) h)
    (hz : 0 < Z) (ha : 0 < a) (hb : 0 < b) (hk : 0 < K)
    (hn : 0 < N) (hm : (0:ℝ) < m) (hx : 0 < x) (hp : 0 ≤ lam+β)
    (nt : ∀ s t : Vec m, ∑ j : Fin N, exp (-γ*stress s t (price6 a b (m/x) j)) ≤ K)
    (tr : ∀ q : ℝ, b*(m/x) ≤ q → ∃ F, Trial6 Z h q γ β lam F) :
    m*log 4 - ((b+a) + (lam+β)/b)*x + log N - log K ≤
      log (Fintype.card L) := by
  let v := m/x
  have hv : 0 < v := div_pos hm hx
  let X := m*log 4 - ((b+a) + (lam+β)/b)*x
  let S (k : Fin N) (j : L) := exp (-γ*stress (Cvr.lo j) (Cvr.hi j) (price6 a b v k))
  have hx' (k : Fin N) : exp X ≤ ∑ j, S k j := by
    obtain ⟨bot,top⟩ := bounds6 (b:=b) ha hv k
    obtain ⟨F,tr'⟩ := tr _ bot
    refine le_trans (exp_le_exp.mpr ?_) (pressure6 Cvr hz tr')
    have e : X = m*log 4 - m*((b+a)*v*(x/m)^2+(lam+β)/(b*v)) := by
      unfold X v
      field_simp
    rw [e]
    have pq := tr'.price
    gcongr
  have hy (j : L) : ∑ k, S k j ≤ K := nt _ _
  have t := calc
    ∑ _ : Fin N, exp X ≤ ∑ k : Fin N, ∑ j, S k j := sum_le_sum (fun k _ => hx' k)
    _ = ∑ j, ∑ k, S k j := sum_comm
    _ ≤ ∑ _ : L, K := sum_le_sum (fun j _ => hy j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  have hpL : 0 < (Fintype.card L:ℝ) :=
    pos_of_mul_pos_left ((mul_pos hn' (exp_pos X)).trans_le t) hk.le
  have hlt := log_le_log (mul_pos hn' (exp_pos X)) t
  rw [log_mul hn'.ne' (exp_pos X).ne',log_mul hpL.ne' hk.ne',log_exp] at hlt
  change X + log N - log K ≤ _
  linarith only [hlt]
#print axioms trials6
#print axioms manyPrices6
end ArcCost.Endpoint
end
