import Invert6
import U6Sharp
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1700000

variable {Z c : ℝ} {h : ℝ → ℝ} {x g : ℕ → ℝ}

theorem uniform6 (H : Curved6 Z c h) {ε : ℝ} (he : 0 < ε) :
    ∃ t R : ℝ, 0 < t ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x ≤ t*m →
      |center6 m-countLog Z h m ((x/m)^2)-rate6 c*x| ≤ ε*x+R := by
  obtain ⟨t,A,ht,f⟩ := nearCriticalLower H he
  obtain ⟨u,B,hu,g⟩ := sharpUpper6 H.length H.curvature H.lower he
  refine ⟨min t u,max A B,lt_min ht hu,?_⟩
  filter_upwards [g,eventually_gt_atTop 0] with m hg hm
  intro x hx hx'
  have h1 := f m hm x (by linarith) (hx'.trans
    (mul_le_mul_of_nonneg_right (min_le_left t u) (Nat.cast_nonneg _)))
  have h2 := hg x hx (hx'.trans
    (mul_le_mul_of_nonneg_right (min_le_right t u) (Nat.cast_nonneg _)))
  unfold center6 rate6
  unfold rate6 at h1
  exact abs_le.mpr ⟨by linarith only [h2,le_max_right A B],
    by linarith only [h1,le_max_left A B]⟩

theorem moving6 (H : Curved6 Z c h) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun m => x m/m) atTop (𝓝 0)) :
    Tendsto (fun m => (center6 m-countLog Z h m ((x m/m)^2))/x m) atTop (𝓝 (rate6 c)) := by
  apply Metric.tendsto_nhds.2
  intro ε he
  obtain ⟨t,R,ht,f⟩ := uniform6 H (half_pos he)
  filter_upwards [f,eventually_gt_atTop 0,hx.eventually (eventually_ge_atTop 1),
    hs.eventually_lt_const ht,hx.eventually (eventually_gt_atTop (R/(ε/2)))] with m hm hm' h h' hr
  have p : 0 < x m := by linarith
  have k := hm (x m) h ((div_lt_iff₀ (by positivity : (0:ℝ) < m)).mp h').le
  rw [Real.dist_eq,div_sub' p.ne',mul_comm (x m) (rate6 c),abs_div,abs_of_pos p,div_lt_iff₀ p]
  exact lt_of_le_of_lt k (by linarith only [(div_lt_iff₀ (half_pos he)).mp hr])

theorem scaleCount6 (H : Curved6 Z c h) (hg : Tendsto g atTop atTop)
    (hs : Tendsto (fun m => g m/m) atTop (𝓝 0)) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun m => (center6 m-countLog Z h m ((r*g m/m)^2))/g m)
      atTop (𝓝 (r*rate6 c)) := by
  have ht : Tendsto (fun m => (r*g m)/m) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using hs.const_mul r
  refine ((moving6 H (hg.const_mul_atTop hr) ht).const_mul r).congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with m hm
  field_simp

lemma log6_top : Tendsto (fun m : ℕ => log m) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma log6_small : Tendsto (fun m : ℕ => log m/m) atTop (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem countCritical6 (H : Curved6 Z c h) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun m : ℕ => (countLog Z h m ((r*log m/m)^2)-m*log 4)/log m)
      atTop (𝓝 (1/2-r*rate6 c)) := by
  refine ((scaleCount6 H log6_top log6_small r hr).const_sub (1/2)).congr' ?_
  filter_upwards [log6_top.eventually (eventually_gt_atTop 0)] with m hm
  unfold center6
  field_simp
  ring

namespace Physical
variable (p : Physical) {a b : ℕ} {d α : ℝ} {L : ℕ → ℕ}

theorem critical6 (H : p.Match a b) (hk : p.κ = 2) (hl : ∀ᶠ m in atTop, 0 < L m)
    (hg : Tendsto g atTop atTop) (hs : Tendsto (fun m => g m/m) atTop (𝓝 0))
    (hd : Tendsto (fun m => loss6 L m/g m) atTop (𝓝 d)) :
    Tendsto (fun m => p.E6 a b L m * ((m:ℝ)/g m)^2)
      atTop (𝓝 ((max 0 d/rate6 p.c6)^2)) :=
  p.invertLimit6 H hl hg hd (scaleCount6 (p.curve6 hk) hg hs)

theorem deficit6 (H : p.Match a b) (hk : p.κ = 2) (hl : ∀ᶠ m in atTop, 0 < L m)
    (hg : Tendsto (loss6 L) atTop atTop)
    (hs : Tendsto (fun m => loss6 L m/m) atTop (𝓝 0)) :
    Tendsto (fun m => p.E6 a b L m * ((m:ℝ)/loss6 L m)^2)
      atTop (𝓝 ((1/rate6 p.c6)^2)) := by
  have hd : Tendsto (fun m => loss6 L m/loss6 L m) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hg.eventually (eventually_gt_atTop 0)] with m h
    exact (div_self h.ne').symm
  simpa using p.critical6 H hk hl hg hs hd

theorem polynomial6 (H : p.Match a b) (hk : p.κ = 2) (hl : ∀ᶠ m in atTop, 0 < L m)
    (hd : Tendsto (fun m => (log (L m)-m*log 4)/log m) atTop (𝓝 α)) :
    Tendsto (fun m => p.E6 a b L m * ((m:ℝ)/log m)^2)
      atTop (𝓝 ((max 0 (1/2-α)/rate6 p.c6)^2)) := by
  refine p.critical6 H hk hl log6_top log6_small ?_
  refine (hd.const_sub (1/2)).congr' ?_
  filter_upwards [log6_top.eventually (eventually_gt_atTop 0)] with m hm
  unfold loss6 center6
  field_simp
  ring

#print axioms critical6
#print axioms polynomial6
#print axioms deficit6
end Physical
end ArcCost.Endpoint
end
