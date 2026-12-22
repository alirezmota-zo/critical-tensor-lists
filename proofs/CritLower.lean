import LArc
import LPrice
/-!
Lower bound with a bounded remainder throughout the physical critical band.
The sum-over-prices argument is adapted from PhysPrice.pressureGrid,
allowing the scalar error to depend on the individual price, and using
the price reserve only at retained indices.
-/
open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2300000
namespace CritLow
variable {m n N : ℕ} {L : Type} [Fintype L] {Z c D γ K a b z x : ℝ} {h : ℝ → ℝ}

lemma varyingGrid (C : Cover m L Z ((x/m)^2) h) (hz : 0 < Z)
    (hm : (0:ℝ) < m) (hx : 0 < x) (hb : 0 < b) (ha : 0 < a)
    (hz' : ∀ q : ℝ, b*(m/x) ≤ q → ∀ u : ℝ, 0 ≤ u → u ≤ a →
      u^2*x ≤ 4*a^2 → z*(b+u)^2 ≤ reward c D-2*(2*slack q))
    (hb' : b^2=3*(log 2)^2*c)
    (hn : 0 < n) (hn' : n ≤ N) (hK : 0 < K)
    (sub : ∀ k : Fin N, k.val < n → (1/(N:ℝ)*k.val)^2*x ≤ 4)
    (dense : ∀ s t : Vec m, ∑ k : Fin N, exp (-γ*burden c s t (price6 a b (m/x) k)) ≤ K)
    (tr : ∀ q : ℝ, b*(m/x) ≤ q → ∃ F,
      Trial Z h c D (2*slack q) γ q F) :
    m*log 4 - 2*b*x + log n - (4*a^2/b-z*(x^2/m)+log K) ≤
      log (Fintype.card L) := by
  let X := m*log 4 - (2*b*x + 4*a^2/b-z*(x^2/m))
  let J : Finset (Fin N) := univ.map ⟨Fin.castLE hn',Fin.castLE_injective hn'⟩
  have cJ : J.card = n := by simp [J]
  let S (k : Fin N) (j : L) :=
    exp (-γ*burden c (C.lo j) (C.hi j) (price6 a b (m/x) k))
  have press (k : Fin N) (hk : k ∈ J) : exp X ≤ ∑ j, S k j := by
    have hval : k.val < n := by
      obtain ⟨i,_,rfl⟩ := mem_map.mp hk
      exact i.isLt
    let q := price6 a b (m/x) k
    have hq : b*(m/x) ≤ q := (bounds6 (b:=b) ha (div_pos hm hx) k).1
    obtain ⟨F,T⟩ := tr q hq
    have low : 0 ≤ a/(N:ℝ)*k.val := by positivity
    have high : a/(N:ℝ)*k.val ≤ a := by
      have hn0 : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
      rw [div_mul_eq_mul_div,div_le_iff₀ hn0]
      gcongr
      exact k.isLt.le
    have sub' : (a/(N:ℝ)*k.val)^2*x ≤ 4*a^2 := by
      have hv := mul_le_mul_of_nonneg_left (sub k hval) (sq_nonneg a)
      convert hv using 1 <;> ring
    have g := pricePay hm hx hb low sub' (hz' q hq _ low high sub') hb' (q:=q) rfl
    refine le_trans (exp_le_exp.mpr ?_) (pressure C hz T)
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
  unfold X at hlt
  linarith only [hlt]



end CritLow
open CritLow

theorem critLower (p : Physical) (hk : p.κ = 2) :
    ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^5 ≤ (m:ℝ)^3 →
      coeff p.c6 (physicalD p)*(x^2/m)-C ≤ Wide.err p.Z p.h p.c6 m x := by
  let b := base p.c6
  let g := coeff p.c6 (physicalD p)
  have hb : 0 < b := basePos p.c6_pos
  have hg : 0 < g := positive p hk
  have hgam : 0 < PhysScalar.gam := by unfold PhysScalar.gam; norm_num
  have ha : (0:ℝ) < 1 := zero_lt_one
  obtain ⟨Q,qok⟩ := eventually_atTop.mp (physicalTrial p hk)
  obtain ⟨r,_,clearR⟩ := clearAbove p.c6
  obtain ⟨K,hK,dens⟩ := dense p.c6 ha hb hgam
  refine ⟨4/b + loss g b + log K + log 2,?_⟩
  filter_upwards [largePrice hb (max Q r),eventually_gt_atTop (0:ℕ)] with m hprice hm x hx hr
  have mp : (0:ℝ) < m := by positivity
  have xp := zero_lt_one.trans_le hx
  have yp : 0 < x^2/m := by positivity
  obtain ⟨hu,hq⟩ := hprice x hx hr
  obtain ⟨N,n,hn,hn',hN,hs,f⟩ := R6Audit.gridRetained hx hu
  obtain ⟨L,i,⟨C⟩,eq⟩ := Nat.sInf_mem (min6 hm (p.curve6 hk) (show 0 < (x/m)^2 by positivity))
  let z := g - loss g b / (x^2/m)
  have cl : clear p.c6 (b*(m/x)) := fun q hq' => clearR q ((le_max_right Q _).trans (hq.trans hq'))
  have reserve : ∀ q : ℝ, b*(m/x) ≤ q → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      u^2*x ≤ 4*(1:ℝ)^2 → z*(b+u)^2 ≤ reward p.c6 (physicalD p)-2*(2*slack q) := by
    intro q hq' u hu0 hu1 hsub
    exact priceReserve mp hx hr p.c6_pos hg hb rfl hu0 hu1 (by simpa using hsub) hq' rfl
  have t := varyingGrid C p.Z_pos mp xp hb ha reserve (baseSq p.c6_pos) hn hn' hK f
    (dens hN (div_pos mp xp) cl) (fun q hq' => qok q ((le_max_left _ r).trans (hq.trans hq')))
  have zz : z*(x^2/m) = g*(x^2/m)-loss g b := by
    unfold z
    rw [sub_mul,div_mul_cancel₀ _ yp.ne']
  rw [zz,one_pow,mul_one] at t
  rw [log_div mp.ne' xp.ne'] at hs
  unfold Wide.err countLog center6
  rw [eq,show rate6 p.c6 = 2*b by unfold b rate6 base; ring]
  change g*(x^2/m) - _ ≤ _
  linarith only [t,hs]

#print axioms critLower
end ArcCost.Endpoint.MD
end
