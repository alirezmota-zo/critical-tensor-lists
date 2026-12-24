import GeneralCubicUniform
open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 3000000

lemma abstractTrialCubic {Z c D z A : ℝ} {h : ℝ → ℝ}
    (hz : 0 < z) (hzZ : z ≤ Z) (hA : 0 ≤ A)
    (hu : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3+A*s^4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in atTop, ∃ F,
      Trial Z h c D (C/q) (PhysScalar.gam/2) q F := by
  obtain ⟨T,hT⟩ := PhysScalar.preparePower c D hz hA
  obtain ⟨q0,hq0⟩ := eventually_atTop.mp hT
  obtain ⟨R,H,a⟩ := hq0 q0 le_rfl
  refine ⟨T 0+1,by linarith only [a.Tnonneg 0 le_rfl],?_⟩
  filter_upwards [hT] with q hq
  obtain ⟨R,H,a⟩ := hq
  exact ⟨PhysScalar.powerTail T c D q R,a.trial hzZ hu⟩
open Refined
set_option maxHeartbeats 2000000
theorem abstractCubicUpper {B Z c D : ℝ} {h : ℝ → ℝ} (hB : 1 ≤ B)
    (hZ : 0 < Z) (hc : 0 < c) (hd : 0 < D) (hD : D ≤ c^2/2)
    (lower : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+D*s^3 ≤ h s) :
    ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ x : ℝ,
      1 ≤ x → x^3 ≤ B*(m:ℝ)^2 →
      Wide.err Z h c m x ≤ coeff c D*(x^2/m)+C := by
  obtain ⟨ha,hb,hk',hp⟩ := params hc hD
  have hb' : qa c < c := by linarith only [hb,ha]
  obtain ⟨J,hJ,cov⟩ := trimmedNetGeneral hB hZ ⟨hc,hd,ha,hb,hk',one_pos⟩ lower
  obtain ⟨A,hA,cnt⟩ := threeKernelsGeneral B hc ha hb' hp J
  refine ⟨log (A*J),?_⟩
  filter_upwards [cov,cnt,eventually_gt_atTop 0,thinGeneral (B:=B) (show 0 < (1:ℝ) by norm_num)] with m cv cn hm thin
  intro x hx hx5
  have hd1 := thin x hx hx5
  have hd3 := reserveGeneral hm hx5
  have hh := cn x hx hx5 fun _ f hf =>
    acceptsGeneral hc ha hb' hk' hJ hm hx hd1 hd3 f hf
  obtain ⟨L,i,cv',hl⟩ := cv x hx hx5
  rw [add_comm]
  exact fromCover hm hZ hA hJ hx cv' (hl.trans (mul_le_mul_of_nonneg_right hh (by positivity)))

open CritLow
theorem abstractCubicLower {B Z c D z A : ℝ} {h : ℝ → ℝ} (hB : 1 ≤ B)
    (hZ : 0 < Z) (hc : 0 < c) (hd : 0 < D) (hD : D ≤ c^2/2)
    (lower : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+D*s^3 ≤ h s)
    (hz : 0 < z) (hzZ : z ≤ Z) (hA : 0 ≤ A)
    (upper : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3+A*s^4) :
    ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x^3 ≤ B*(m:ℝ)^2 →
      coeff c D*(x^2/m)-C ≤ Wide.err Z h c m x := by
  let b := base c
  let g := coeff c D
  have hb : 0 < b := basePos hc
  have hg : 0 < g := (params hc hD).2.2.2
  have hgam : 0 < PhysScalar.gam/2 := by unfold PhysScalar.gam; norm_num
  have ha : (0:ℝ) < 1 := zero_lt_one
  obtain ⟨F,hF,ht⟩ := abstractTrialCubic hz hzZ hA upper
  obtain ⟨Q,qok⟩ := eventually_atTop.mp ht
  obtain ⟨r,_,clearR⟩ := clearAbove c
  obtain ⟨K,hK,dens⟩ := dense c ha hb hgam
  obtain ⟨hqa,hqac,hqk,_⟩ := params hc hD
  obtain ⟨J,hJ,cv⟩ := trimmedNetGeneral hB hZ ⟨hc,hd,hqa,hqac,hqk,one_pos⟩ lower
  let δ := b / max 1 (max Q r)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨4/b + cubicLossGeneral g b F B + log K + log 2,?_⟩
  filter_upwards [Refined.thinGeneral (B:=B) hd, Refined.thinGeneral (B:=B) (show 0 < (1:ℝ) by norm_num),eventually_gt_atTop (0:ℕ),cv] with m hprice hthin hm cvm x hx hr
  have mp : (0:ℝ) < m := by positivity
  have xp := zero_lt_one.trans_le hx
  have yp : 0 < x^2/m := by positivity
  have hu := (div_le_one mp).mp (hthin x hx hr)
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
  obtain ⟨L₀,i₀,C₀,_⟩ := cvm x hx hr
  have hhmem : Fintype.card L₀ ∈ sizes Z h m ((x/m)^2) := ⟨L₀,i₀,C₀,rfl⟩
  obtain ⟨L,i,⟨C⟩,eq⟩ := Nat.sInf_mem (Set.nonempty_of_mem hhmem)
  let z := g - cubicLossGeneral g b F B / (x^2/m)
  have cl : clear c (b*(m/x)) := fun q hq' => clearR q ((le_max_right Q _).trans (hq.trans hq'))
  have reserve : ∀ q : ℝ, b*(m/x) ≤ q → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      u^2*x ≤ 4*(1:ℝ)^2 → z*(b+u)^2 ≤ reward c D-2*(F/q) := by
    intro q hq' u hu0 hu1 hsub
    exact priceReserveGeneral hB mp hx hr hc hg hb rfl rfl hF hu0 hu1 (by simpa using hsub) hq' rfl
  have t := varyingGridCubic (fun q => F/q) C hZ mp xp hb ha reserve (baseSq hc) hn hn' hK f
    (dens hN (div_pos mp xp) cl) (fun q hq' => qok q ((le_max_left _ r).trans (hq.trans hq')))
  have zz : z*(x^2/m) = g*(x^2/m)-cubicLossGeneral g b F B := by
    unfold z
    rw [sub_mul,div_mul_cancel₀ _ yp.ne']
  rw [zz,one_pow,mul_one] at t
  rw [log_div mp.ne' xp.ne'] at hs
  unfold Wide.err countLog center6
  rw [eq,show rate6 c = 2*b by unfold b rate6 base; ring]
  change g*(x^2/m) - _ ≤ _
  linarith only [t,hs]


theorem abstractCubicUniform {B Z c D z A : ℝ} {h : ℝ → ℝ} (hB : 1 ≤ B)
    (hZ : 0 < Z) (hc : 0 < c) (hd : 0 < D) (hD : D ≤ c^2/2)
    (lower : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+D*s^3 ≤ h s)
    (hz : 0 < z) (hzZ : z ≤ Z) (hA : 0 ≤ A)
    (upper : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3+A*s^4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x →
      x^3 ≤ B*(m:ℝ)^2 → |Wide.err Z h c m x - coeff c D*(x^2/m)| ≤ C := by
  obtain ⟨U,hU⟩ := abstractCubicUpper hB hZ hc hd hD lower
  obtain ⟨L,hL⟩ := abstractCubicLower hB hZ hc hd hD lower hz hzZ hA upper
  refine ⟨|U|+|L|+1,by positivity,?_⟩
  filter_upwards [hU,hL] with m u l
  intro x hx hb
  rw [abs_le]
  constructor <;> linarith only [u x hx hb,l x hx hb,le_abs_self U,le_abs_self L,abs_nonneg U,abs_nonneg L]
theorem abstractCubicAttained {B Z c D z A : ℝ} {h : ℝ → ℝ} (hB : 1 ≤ B)
    (hZ : 0 < Z) (hc : 0 < c) (hd : 0 < D) (hD : D ≤ c^2/2)
    (lower : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+D*s^3 ≤ h s)
    (hz : 0 < z) (hzZ : z ≤ Z) (hA : 0 ≤ A)
    (upper : ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+D*s^3+A*s^4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x →
      x^3 ≤ B*(m:ℝ)^2 →
      let S := sizes Z h m ((x/m)^2)
      IsLeast S (sInf S) ∧ 0 < sInf S ∧
      |log (↑(sInf S):ℝ)-center6 m+1/2*log x+rate6 c*x-coeff c D*(x^2/m)| ≤ C := by
  obtain ⟨M,hM,bnd⟩ := abstractCubicUniform hB hZ hc hd hD lower hz hzZ hA upper
  obtain ⟨ha,hac,hk,_⟩ := params hc hD
  obtain ⟨J,hJ,cv⟩ := trimmedNetGeneral hB hZ ⟨hc,hd,ha,hac,hk,one_pos⟩ lower
  refine ⟨M,hM,?_⟩
  filter_upwards [bnd,cv] with m b cv
  intro x hx hxb
  dsimp only
  obtain ⟨L,i,C,_⟩ := cv x hx hxb
  have hmem : Fintype.card L ∈ sizes Z h m ((x/m)^2) := ⟨L,i,C,rfl⟩
  have mi := Nat.sInf_mem (Set.nonempty_of_mem hmem)
  refine ⟨⟨mi,fun _ hx' => Nat.sInf_le hx'⟩,?_,?_⟩
  · obtain ⟨L,i,⟨cov⟩,eq⟩ := mi
    obtain ⟨l,_⟩ := cov.covers (fun _ => 0) (fun _ => ⟨le_rfl,hZ.le⟩)
    have : Nonempty L := ⟨l⟩
    rw [eq]
    exact Fintype.card_pos
  · exact b x hx hxb
#print axioms abstractCubicAttained
#print axioms abstractTrialCubic
#print axioms abstractCubicUpper
#print axioms abstractCubicLower
#print axioms abstractCubicUniform
end ArcCost.Endpoint.MD
end
