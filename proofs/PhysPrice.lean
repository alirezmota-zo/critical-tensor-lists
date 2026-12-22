import PhysDense
open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2300000

variable {m n N : ℕ} {L : Type} [Fintype L] {Z c D ε γ K a b z x u q : ℝ} {h : ℝ → ℝ}

def base (c : ℝ) := log 2 * sqrt (3*c)
lemma basePos (hc : 0 < c) : 0 < base c := by unfold base; positivity
lemma baseSq (hc : 0 < c) : (base c)^2 = 3*(log 2)^2*c := by
  unfold base
  rw [mul_pow,sq_sqrt (by positivity)]
  ring
lemma baseReward (hc : 0 < c) (D : ℝ) : coeff c D * (base c)^2 = reward c D := by
  rw [baseSq hc]
  unfold reward coeff
  field_simp

def ScalarLaw (Z c D : ℝ) (h : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ q : ℝ in atTop, ∃ F : ℝ → ℝ, Trial Z h c D ε γ q F

lemma priceChoice (hc : 0 < c) (hz : z < coeff c D) :
    ∃ ε a : ℝ, 0 < ε ∧ 0 < a ∧ ∀ u : ℝ, 0 ≤ u → u ≤ a →
       z*(base c+u)^2 ≤ reward c D - 2*ε := by
  have lt : z*(base c)^2 < reward c D := by
    rw [← baseReward hc D]
    exact mul_lt_mul_of_pos_right hz (pow_pos (basePos hc) _)
  let ε := (reward c D-z*(base c)^2)/4
  have he : 0 < ε := by unfold ε; linarith
  have ht : Tendsto (fun u : ℝ => z*(base c+u)^2) (𝓝 (0:ℝ)) (𝓝 (z*(base c)^2)) := by
    simpa using ((tendsto_id : Tendsto (fun z : ℝ => z) (𝓝 0) (𝓝 0)).const_add (base c) |>.pow 2 |>.const_mul z)
  have g := ht.eventually_lt_const (show z*(base c)^2 < reward c D-2*ε by unfold ε; linarith)
  obtain ⟨δ,hδ,q⟩ := Metric.eventually_nhds_iff.mp g
  refine ⟨ε,δ/2,he,by positivity,?_⟩
  intro u hu hv
  exact (q (y:=u) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hu]; linarith)).le

lemma pricePay (hm : (0:ℝ) < m) (hx : 0 < x) (hb : 0 < b) (hu : 0 ≤ u)
    (hsub : u^2*x ≤ 4*a^2) (hprice : z*(b+u)^2 ≤ reward c D-2*ε)
    (hbase : b^2=3*(log 2)^2*c) (hq : q=(b+u)*(m/x)) :
    m*(q*(x/m)^2+(3*(log 2)^2*c/q-(reward c D-2*ε)/q^2)) ≤
      2*b*x + 4*a^2/b-z*(x^2/m) := by
  have hp : 0 < b+u := by positivity
  rw [←hbase,hq]
  calc
    _ = 2*b*x+u^2*x/(b+u) - (reward c D-2*ε)/(b+u)^2*(x^2/m) := by
      field_simp; ring
    _ ≤ _ := by
      apply sub_le_sub
      · apply add_le_add le_rfl
        exact (div_le_div_of_nonneg_right hsub hp.le).trans
          (div_le_div_of_nonneg_left (by positivity) hb (by linarith))
      · exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (pow_pos hp _)).mpr hprice)
          (by positivity)

lemma pressureGrid (C : Cover m L Z ((x/m)^2) h) (hz : 0 < Z)
    (hm : (0:ℝ) < m) (hx : 0 < x) (hb : 0 < b) (ha : 0 < a)
    (hz' : ∀ u : ℝ, 0 ≤ u → u ≤ a → z*(b+u)^2 ≤ reward c D-2*ε)
    (hb' : b^2=3*(log 2)^2*c)
    (hn : 0 < n) (hn' : n ≤ N) (hK : 0 < K)
    (sub : ∀ k : Fin N, k.val < n → (1/(N:ℝ)*k.val)^2*x ≤ 4)
    (dense : ∀ s t : Vec m, ∑ k : Fin N, exp (-γ*burden c s t (price6 a b (m/x) k)) ≤ K)
    (tr : ∀ q : ℝ, b*(m/x) ≤ q → ∃ F,
      Trial Z h c D ε γ q F) :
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
    obtain ⟨F,T⟩ := tr q (bounds6 (b:=b) ha (div_pos hm hx) k).1
    have low : 0 ≤ a/(N:ℝ)*k.val := by positivity
    have high : a/(N:ℝ)*k.val ≤ a := by
      have hn0 : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
      rw [div_mul_eq_mul_div,div_le_iff₀ hn0]
      gcongr
      exact k.isLt.le
    have sub' : (a/(N:ℝ)*k.val)^2*x ≤ 4*a^2 := by
      have hv := mul_le_mul_of_nonneg_left (sub k hval) (sq_nonneg a)
      convert hv using 1 <;> ring
    have g := pricePay hm hx hb low sub' (hz' _ low high) hb' (q:=q) rfl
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


structure Regime (X : ℕ → ℝ) : Prop where
  positive : ∀ᶠ m in atTop, 1 ≤ X m
  small : Tendsto (fun m => X m/m) atTop (𝓝 0)
  large : Tendsto (fun m => (X m)^2/m) atTop atTop

lemma Regime.inBand {X : ℕ → ℝ} (g : Regime X) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop, X m ≤ t*m := by
  filter_upwards [g.small.eventually_lt_const ht,eventually_gt_atTop 0] with m h hm
  exact ((div_lt_iff₀ (by positivity : (0:ℝ)< m)).mp h).le

lemma Regime.bigQ {X : ℕ → ℝ} (g : Regime X) (hb : 0 < b) :
    Tendsto (fun m : ℕ => b*(m/X m)) atTop atTop := by
  apply tendsto_atTop.2
  intro A
  let T := max 1 A
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [g.positive,g.inBand (div_pos hb hT)] with m hp hx
  refine (le_max_right 1 A).trans ?_
  rw [div_mul_eq_mul_div] at hx
  rw [←mul_div_assoc,le_div_iff₀ (zero_lt_one.trans_le hp),mul_comm]
  exact (le_div_iff₀ hT).mp hx

theorem lowerBound (H : Curved6 Z c h) (sc : ScalarLaw Z c D h)
    {X : ℕ → ℝ} (g : Regime X) (hz : z < coeff c D) :
    ∀ᶠ m : ℕ in atTop, z ≤ dev Z h c m (X m) := by
  let b := base c
  have hb : 0 < b := basePos H.curvature
  obtain ⟨z',hz',hz''⟩ := exists_between hz
  obtain ⟨ε,a,he,ha,price⟩ := priceChoice H.curvature hz''
  obtain ⟨γ,hg,T⟩ := sc ε he
  obtain ⟨Q,qok⟩ := eventually_atTop.mp T
  obtain ⟨r,_,clearR⟩ := clearAbove c
  obtain ⟨K,hK,dens⟩ := dense c ha hb hg
  have drop := g.large.const_mul_atTop (sub_pos.mpr hz')
  filter_upwards [g.positive,g.inBand zero_lt_one,eventually_gt_atTop 0,
    (g.bigQ hb).eventually (eventually_ge_atTop Q),(g.bigQ hb).eventually (eventually_ge_atTop r),
    drop.eventually (eventually_ge_atTop (4*a^2/b+log K+log 2))]
    with m hx hu hm hq hr hd
  have mp : (0:ℝ) < m := by positivity
  have xp := zero_lt_one.trans_le hx
  rw [one_mul] at hu
  obtain ⟨N,n,hn,hn',hN,hs,f⟩ := R6Audit.gridRetained hx hu
  obtain ⟨L,i,⟨C⟩,eq⟩ := Nat.sInf_mem (min6 hm H (show 0 < (X m/m)^2 by positivity))
  have cl : clear c (b*(m/X m)) := fun q hq' => clearR q (hr.trans hq')
  have p := pressureGrid C H.length mp xp hb ha price (baseSq H.curvature) hn hn' hK f
    (dens hN (div_pos mp xp) cl) (fun q hq' => qok q (hq.trans hq'))
  rw [log_div mp.ne' xp.ne'] at hs
  change 4*a^2/b+log K+log 2 ≤ (z'-z)*((X m)^2/m) at hd
  unfold dev Wide.err countLog center6
  rw [eq,le_div_iff₀ (by positivity : 0 < (X m)^2/m)]
  rw [show rate6 c = 2*b by unfold b rate6 base; ring]
  linarith only [p,hs,hd]

#print axioms lowerBound
end ArcCost.Endpoint.MD
end
