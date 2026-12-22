import SharpPrice6
open Real Filter Finset Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 2600000
variable {m n N : ℕ} {L : Type} [Fintype L] {x b Z γ β K : ℝ} {h : ℝ → ℝ}

lemma sharpPressure6 (C : Cover m L Z ((x/m)^2) h) (hz : 0 < Z)
    (hm : (0:ℝ) < m) (hx : 0 < x) (hx' : x^2 ≤ m) (hb : 0 < b) (he : 0 < β)
    (hn : 0 < n) (hn' : n ≤ N) (hK : 0 < K)
    (sub : ∀ k : Fin N, k.val < n → (1/(N:ℝ)*k.val)^2*x ≤ 4)
    (dense : ∀ s t : Vec m, ∑ k : Fin N, exp (-γ*stress s t (price6 1 b (m/x) k)) ≤ K)
    (tr : ∀ q : ℝ, b*(m/x) ≤ q → ∃ F,
      Trial6 Z h q γ (β/q) (b^2+2*(b^2)^2/q) F) :
    m*log 4 - 2*b*x + log n - (4/b+(2*(b^2)^2+β)/b^2+log K) ≤
      log (Fintype.card L) := by
  let e := 2*(b^2)^2+β
  have he' : 0 < e := by unfold e; positivity
  let X := m*log 4 - (2*b*x + (4/b+e/b^2))
  let J : Finset (Fin N) := univ.map ⟨Fin.castLE hn',Fin.castLE_injective hn'⟩
  have cJ : J.card = n := by simp [J]
  let S (k : Fin N) (j : L) :=
    exp (-γ*stress (C.lo j) (C.hi j) (price6 1 b (m/x) k))
  have press (k : Fin N) (hk : k ∈ J) : exp X ≤ ∑ j, S k j := by
    have hval : k.val < n := by
      obtain ⟨i,_,rfl⟩ := mem_map.mp hk
      exact i.isLt
    let q := price6 1 b (m/x) k
    obtain ⟨F,T⟩ := tr q (bounds6 (b:=b) zero_lt_one (div_pos hm hx) k).1
    have g := optimizePrice6 hm hx hx' hb (by positivity) (sub k hval) he' (q:=q) rfl
    refine le_trans (exp_le_exp.mpr ?_) (pressure6 C hz T)
    rw [show b^2+2*(b^2)^2/q+β/q=b^2+e/q by unfold e; ring]
    exact sub_le_sub_left g _
  have hy (j : L) : ∑ k ∈ J, S k j ≤ K :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun k _ _ => (exp_pos _).le)).trans
      (dense (C.lo j) (C.hi j))
  have t := calc
    ∑ _ ∈ J, exp X ≤ ∑ k ∈ J, ∑ j, S k j := sum_le_sum press
    _ = ∑ j, ∑ k ∈ J, S k j := sum_comm
    _ ≤ ∑ _ : L, K := sum_le_sum (fun j _ => hy j)
  simp only [sum_const,cJ,card_univ,nsmul_eq_mul] at t
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hpL : 0 < (Fintype.card L:ℝ) :=
    pos_of_mul_pos_left ((mul_pos hp (exp_pos X)).trans_le t) hK.le
  have hlt := log_le_log (mul_pos hp (exp_pos X)) t
  rw [log_mul hp.ne' (exp_pos X).ne',log_mul hpL.ne' hK.ne',log_exp] at hlt
  unfold X e at hlt
  linarith only [hlt]

lemma cubicArc6 (p : Physical) (hk : p.κ = 2) :
    ∃ D z : ℝ, 0 < D ∧ 0 < z ∧ ∀ s ∈ Set.Icc 0 z, p.h s ≤ 2*s+p.c6*s^2+D*s^3 := by
  let C := p.c6+1
  have hC : p.c6 < C := lt_add_of_pos_right _ zero_lt_one
  have hc := p.c6_pos.trans hC
  obtain ⟨z,hz,g⟩ := p.c6_upper hk hC
  have hp := p.P_pos
  have hi := p.hξ
  let D := (4*C+C^2)/(2*p.ξ*p.P)
  refine ⟨D,min z (min p.Z 1),by unfold D; positivity,
    lt_min hz (lt_min p.Z_pos zero_lt_one),?_⟩
  intro s hs
  obtain ⟨sz,h⟩ := le_min_iff.mp hs.2
  obtain ⟨sZ,s1⟩ := le_min_iff.mp h
  have hcur := p.curvature6 ⟨hs.1,sZ⟩
  have low := p.support hs.1
  rw [hk] at low hcur
  have sp := hs.1
  have sq := pow_le_pow_left₀ (show 0 ≤ p.h s by linarith)
    (g s ⟨sp,sz⟩) 2
  have e := mul_le_mul_of_nonneg_left s1 (show 0 ≤ C^2*s^3 by positivity)
  have eq : 2*p.ξ*p.P*D=4*C+C^2 := mul_div_cancel₀ _ (by positivity)
  have eq' : 2*p.ξ*p.P*p.c6=4+(p.ξ/p.ζ)^2 := mul_div_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*p.ξ*p.P by positivity)
  linarith only [hcur,sq,e,congrArg (fun t : ℝ => t*s^3) eq,congrArg (fun t : ℝ => t*s^2) eq']

#print axioms sharpPressure6
#print axioms cubicArc6
end ArcCost.Endpoint
end
