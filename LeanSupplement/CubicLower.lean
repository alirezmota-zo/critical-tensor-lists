import LArc
import LPrice
import CubicTrialTail
import CubicTrialPrepare
import CubicBand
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

lemma varyingGridCubic (ε : ℝ → ℝ) (C : Cover m L Z ((x/m)^2) h) (hz : 0 < Z)
    (hm : (0:ℝ) < m) (hx : 0 < x) (hb : 0 < b) (ha : 0 < a)
    (hz' : ∀ q : ℝ, b*(m/x) ≤ q → ∀ u : ℝ, 0 ≤ u → u ≤ a →
      u^2*x ≤ 4*a^2 → z*(b+u)^2 ≤ reward c D-2*ε q)
    (hb' : b^2=3*(log 2)^2*c)
    (hn : 0 < n) (hn' : n ≤ N) (hK : 0 < K)
    (sub : ∀ k : Fin N, k.val < n → (1/(N:ℝ)*k.val)^2*x ≤ 4)
    (dense : ∀ s t : Vec m, ∑ k : Fin N, exp (-γ*burden c s t (price6 a b (m/x) k)) ≤ K)
    (tr : ∀ q : ℝ, b*(m/x) ≤ q → ∃ F,
      Trial Z h c D (ε q) γ q F) :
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

lemma physicalTrialCubic (p : Physical) (hk : p.κ = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in atTop, ∃ F,
      Trial p.Z p.h p.c6 (physicalD p) (C/q) (PhysScalar.gam/2) q F := by
  obtain ⟨z,A,hz,hzZ,hA,hu⟩ := fourthBound p hk
  obtain ⟨T,hT⟩ := PhysScalar.preparePower p.c6 (physicalD p) hz hA
  obtain ⟨q0,hq0⟩ := eventually_atTop.mp hT
  obtain ⟨R,H,a⟩ := hq0 q0 le_rfl
  refine ⟨T 0+1,by linarith only [a.Tnonneg 0 le_rfl],?_⟩
  filter_upwards [hT] with q hq
  obtain ⟨R,H,a⟩ := hq
  exact ⟨PhysScalar.powerTail T p.c6 (physicalD p) q R,a.trial hzZ hu⟩

def cubicLoss (g b C : ℝ) := (g*(2*b+1)*2+2*C/b)/b^2

lemma priceReserveCubic {m x c D z b g v q C : ℝ}
    (hm : 0 < m) (hx : 1 ≤ x) (hr : x^3 ≤ m^2)
    (hc : 0 < c) (hg : 0 < g) (hb : 0 < b) (heq : b = base c)
    (hg' : g = coeff c D) (hC : 0 < C)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hsub : v^2*x ≤ 4) (hq : b*(m/x) ≤ q)
    (hz : z = g-cubicLoss g b C/(x^2/m)) :
    z*(b+v)^2 ≤ reward c D - 2*(C/q) := by
  have hp : 0 < x := by linarith
  have hqp : 0 < q := lt_of_lt_of_le (by positivity) hq
  let Y := x^2/m
  have hY : 0 < Y := by unfold Y; positivity
  have hY2 : Y^2 ≤ x := by
    unfold Y
    rw [div_pow,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hr hp.le]
  have h1 : v*Y ≤ 2 := by
    have hh : (v*Y)^2 ≤ 4 := by rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hY2 (sq_nonneg v)).trans hsub
    nlinarith only [hh,sq_nonneg (v*Y-2)]
  have h2 : (C/q)*Y ≤ C/b := by
    apply (le_div_iff₀ hb).2
    have hy : b*Y ≤ q := by
      have hx' : Y ≤ m/x := by
        unfold Y
        apply (le_div_iff₀ hp).2
        rw [div_mul_eq_mul_div,div_le_iff₀ hm]
        simpa [pow_succ, pow_two] using hr
      exact (mul_le_mul_of_nonneg_left hx' hb.le).trans hq
    have hh : Y/q*b ≤ 1 := by
      rw [div_mul_eq_mul_div]
      exact (div_le_one hqp).2 (by simpa [mul_comm] using hy)
    calc
      _ = C*(Y/q*b) := by ring
      _ ≤ C*1 := mul_le_mul_of_nonneg_left hh hC.le
      _ = C := by ring
  have hv2 : v^2 ≤ v := by nlinarith only [hv,hv']
  have here : g*((b+v)^2-b^2)*Y ≤ g*(2*b+1)*2 := by
    calc
      _ ≤ g*((2*b+1)*v)*Y := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hv2]) hg.le) hY.le
      _ = g*(2*b+1)*(v*Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have pay : g*(2*b+1)*2+2*C/b ≤ cubicLoss g b C*(b+v)^2 := by
    calc
      _ = cubicLoss g b C * b^2 := (div_mul_cancel₀ _ (by positivity : b^2 ≠ 0)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by gcongr; linarith only [hv])
        (by unfold cubicLoss; positivity)
  rw [hz,←baseReward hc D,←heq,←hg']
  apply le_of_mul_le_mul_right _ hY
  change (g-cubicLoss g b C/Y)*(b+v)^2*Y ≤ (g*b^2-2*(C/q))*Y
  rw [mul_right_comm (g-cubicLoss g b C/Y),sub_mul,div_mul_cancel₀ _ hY.ne']
  have h2' : 2*(C/q)*Y ≤ 2*C/b := by
    calc
      _ = 2*((C/q)*Y) := by ring
      _ ≤ 2*(C/b) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = _ := by ring
  have main : g*((b+v)^2-b^2)*Y+2*(C/q)*Y ≤ cubicLoss g b C*(b+v)^2 := by
    linarith only [pay,here,h2']
  calc
    _ = g*b^2*Y - 2*(C/q)*Y +
        (g*((b+v)^2-b^2)*Y+2*(C/q)*Y-cubicLoss g b C*(b+v)^2) := by ring
    _ ≤ g*b^2*Y - 2*(C/q)*Y := by linarith only [main]
    _ = _ := by ring

theorem critLowerCubic (p : Physical) (hk : p.κ = 2) :
    ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^3 ≤ (m:ℝ)^2 →
      coeff p.c6 (physicalD p)*(x^2/m)-C ≤ Wide.err p.Z p.h p.c6 m x := by
  let b := base p.c6
  let g := coeff p.c6 (physicalD p)
  have hb : 0 < b := basePos p.c6_pos
  have hg : 0 < g := positive p hk
  have hgam : 0 < PhysScalar.gam/2 := by unfold PhysScalar.gam; norm_num
  have ha : (0:ℝ) < 1 := zero_lt_one
  obtain ⟨F,hF,ht⟩ := physicalTrialCubic p hk
  obtain ⟨Q,qok⟩ := eventually_atTop.mp ht
  obtain ⟨r,_,clearR⟩ := clearAbove p.c6
  obtain ⟨K,hK,dens⟩ := dense p.c6 ha hb hgam
  let δ := b / max 1 (max Q r)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨4/b + cubicLoss g b F + log K + log 2,?_⟩
  filter_upwards [Refined.thinCubic hd,eventually_gt_atTop (0:ℕ)] with m hprice hm x hx hr
  have mp : (0:ℝ) < m := by positivity
  have xp := zero_lt_one.trans_le hx
  have yp : 0 < x^2/m := by positivity
  have hu := (div_le_one mp).mp (Refined.bandCubic hm hx hr).1
  have hh := hprice x hx hr
  have hq : max Q r ≤ b*(m/x) := by
    unfold δ at hh
    have hmax : 0 < max 1 (max Q r) := by positivity
    have hhh := (le_div_iff₀ hmax).mp hh
    have h' : max 1 (max Q r) ≤ b*(m/x) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ xp).2
      field_simp at hhh ⊢
      linarith only [hhh]
    exact (le_max_right _ _).trans h'
  obtain ⟨N,n,hn,hn',hN,hs,f⟩ := R6Audit.gridRetained hx hu
  obtain ⟨L,i,⟨C⟩,eq⟩ := Nat.sInf_mem (min6 hm (p.curve6 hk) (show 0 < (x/m)^2 by positivity))
  let z := g - cubicLoss g b F / (x^2/m)
  have cl : clear p.c6 (b*(m/x)) := fun q hq' => clearR q ((le_max_right Q _).trans (hq.trans hq'))
  have reserve : ∀ q : ℝ, b*(m/x) ≤ q → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      u^2*x ≤ 4*(1:ℝ)^2 → z*(b+u)^2 ≤ reward p.c6 (physicalD p)-2*(F/q) := by
    intro q hq' u hu0 hu1 hsub
    exact priceReserveCubic mp hx hr p.c6_pos hg hb rfl rfl hF hu0 hu1 (by simpa using hsub) hq' rfl
  have t := varyingGridCubic (fun q => F/q) C p.Z_pos mp xp hb ha reserve (baseSq p.c6_pos) hn hn' hK f
    (dens hN (div_pos mp xp) cl) (fun q hq' => qok q ((le_max_left _ r).trans (hq.trans hq')))
  have zz : z*(x^2/m) = g*(x^2/m)-cubicLoss g b F := by
    unfold z
    rw [sub_mul,div_mul_cancel₀ _ yp.ne']
  rw [zz,one_pow,mul_one] at t
  rw [log_div mp.ne' xp.ne'] at hs
  unfold Wide.err countLog center6
  rw [eq,show rate6 p.c6 = 2*b by unfold b rate6 base; ring]
  change g*(x^2/m) - _ ≤ _
  linarith only [t,hs]

#print axioms physicalTrialCubic
#print axioms critLowerCubic
end ArcCost.Endpoint.MD
end
