import R4Compare
open Real Filter Topology ArcCost ArcCost.Endpoint
noncomputable section
namespace R6Audit
set_option maxHeartbeats 2000000

theorem deepTensor (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, ∀ᶠ m : ℕ in atTop, ∀ δ : ℝ, 0 < δ → (2+η)*log m ≤ -log δ →
      ∀ (F : Type) [Field F] (U : Type) [Fintype U] [Nontrivial U]
        (A B' C D : Fin m → U), SquareTree A B' C D →
      |log (↑(sInf (p.tensorSizes F A B' C D a b δ)) : ℝ) -
        center6 m - log (-log δ)| ≤ B := by
  obtain ⟨R,hR⟩ := deepCounts (p.curve6 hk) hη
  refine ⟨R,?_⟩
  filter_upwards [hR,eventually_gt_atTop 0] with m hm hp
  intro δ hd hu F f U u nu A B' C D tree
  rw [p.tensorSizes_eq F H hp tree hd.le]
  exact hm δ hd hu

theorem deepInverse (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2)
    {L : ℕ → ℕ} (hl : ∀ᶠ m in atTop, 0 < L m)
    (hg : ∀ᶠ m : ℕ in atTop, log m ≤ -loss6 L m) :
    ∃ B : ℝ, ∀ᶠ m : ℕ in atTop,
      0 < p.E6 a b L m ∧ p.E6 a b L m < 1 ∧
      |depth (p.E6 a b L m) + loss6 L m| ≤ B := by
  have hlim : Tendsto (loss6 L) atTop atBot := by
    refine tendsto_atBot.2 fun t => ?_
    filter_upwards [hg,log6_top.eventually (eventually_ge_atTop (-t))] with m hu hlog
    change -t ≤ log m at hlog
    linarith
  obtain ⟨u,v,hu,hv,T⟩ := p.surplus6 H hk hl hlim
  refine ⟨|log u|+|log (v+2)|,?_⟩
  filter_upwards [hl,hg,T,eventually_gt_atTop 0,log6_top.eventually (eventually_ge_atTop 0)]
    with m hL hh hT hm hm'
  change 0 ≤ log m at hm'
  let _ : NeZero (L m) := ⟨hL.ne'⟩
  have he : 0 < p.E6 a b L m := p.positive (L:=Fin (L m)) H hm
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [log_mul (by positivity) he.ne',log_pow] at hT
  norm_num at hT
  have lo : u*exp (-loss6 L m) ≤ -log (p.E6 a b L m) := by linarith only [hT.1,hm']
  have hi : -log (p.E6 a b L m) ≤ (v+2)*exp (-loss6 L m) := by
    linarith only [hT.2,hh,Real.add_one_le_exp (-loss6 L m)]
  have hpos := mul_pos hu (exp_pos (-loss6 L m))
  have lu := log_le_log hpos lo
  have lv := log_le_log (hpos.trans_le lo) hi
  rw [log_mul hu.ne' (exp_pos _).ne',log_exp] at lu
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at lv
  refine ⟨he,?_,?_⟩
  · apply (log_lt_log_iff he zero_lt_one).mp
    rw [log_one]
    linarith only [lo,hpos]
  unfold depth
  apply abs_le.mpr
  constructor
  · linarith only [lu,neg_le_abs (log u),abs_nonneg (log (v+2))]
  · linarith only [lv,le_abs_self (log (v+2)),abs_nonneg (log u)]

theorem rateDeep (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2)
    {L : ℕ → ℕ} (hl : ∀ᶠ m in atTop, 0 < L m)
    {ρ : ℝ} (hr : log 4 < ρ) (ht : Tendsto (fun m : ℕ => log (L m)/m) atTop (𝓝 ρ)) :
    ∃ B : ℝ, ∀ᶠ m : ℕ in atTop,
      0 < p.E6 a b L m ∧ p.E6 a b L m < 1 ∧
      |log (-log (p.E6 a b L m)) -
        (log (L m) - m*log 4 - (1/2)*log m)| ≤ B := by
  have ha : Tendsto (fun m : ℕ => log 4 + (3/2)*(log m/m)) atTop (𝓝 (log 4)) := by
    simpa using (log6_small.const_mul (3/2)).const_add (log 4)
  have hg : ∀ᶠ m : ℕ in atTop, log m ≤ -loss6 L m := by
    obtain ⟨z,hz,hz'⟩ := exists_between hr
    filter_upwards [ha.eventually (gt_mem_nhds hz),ht.eventually (lt_mem_nhds hz'),eventually_gt_atTop 0]
      with m g₁ g₂ hm
    have g := lt_trans g₁ g₂
    have hp : (0:ℝ) < m := by exact_mod_cast hm
    change log 4 + 3/2*(log m/m) < log (L m)/m at g
    field_simp at g
    unfold loss6 center6
    linarith
  obtain ⟨B,T⟩ := deepInverse p H hk hl hg
  refine ⟨B,?_⟩
  filter_upwards [T] with m hm
  refine ⟨hm.1,hm.2.1,?_⟩
  convert hm.2.2 using 2
  unfold depth loss6 center6
  ring

#print axioms deepTensor
#print axioms deepInverse
#print axioms rateDeep
end R6Audit
end
