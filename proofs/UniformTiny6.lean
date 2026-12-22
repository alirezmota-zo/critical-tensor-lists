import TinyLower6
import Moving6
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 2200000
variable {Z c : ℝ} {h : ℝ → ℝ}

theorem tinyLower6 (H : Curved6 Z c h) :
    ∃ R : ℝ, ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 0 < x → x ≤ 1 →
      center6 m + log (1-log x) - R ≤ countLog Z h m ((x/m)^2) := by
  obtain ⟨γ,M,lam,hg,hM,hl,T⟩ := tinyTrial6 H
  obtain ⟨K,hK,dense⟩ := dense6 zero_lt_one zero_lt_one hg
  refine ⟨2+lam+1 + 2*log 2 + log (4*M*exp γ) + log (4*(2*K)),?_⟩
  filter_upwards [T,eventually_gt_atTop 0] with m tr hm
  intro x hx hx'
  obtain ⟨n,hn,hn',hb⟩ := dyadic6 hx hx'
  obtain ⟨N,hN,hN',g⟩ := gridCard6 hm
  obtain ⟨L,i,⟨C⟩,eq⟩ := Nat.sInf_mem (min6 hm H (show 0 < (x/m)^2 by positivity))
  have h1 := dyadicPressure6 C H.length hm hx hx' hl hg hM hK hb
    (N:=N) (fun _ hv => dense hN' hv) tr
  have rn : (0:ℝ) < n := by exact_mod_cast hn
  have rN : (0:ℝ) < N := by exact_mod_cast hN
  have rp : 0 < (Fintype.card L:ℝ) := by
    obtain ⟨l,_⟩ := C.covers (fun _ => 0) (fun _ => ⟨le_rfl,H.length.le⟩)
    have : Nonempty L := ⟨l⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have p : 0 < 1-log x := by linarith [log_nonpos hx.le hx']
  have a := log_le_log p hn'
  rw [log_mul (by norm_num) rn.ne'] at a
  have b := log_le_log (by positivity) h1
  rw [log_mul rn.ne' (by positivity),log_mul rN.ne' (by positivity),log_exp,
    log_mul (by positivity : 4*M*exp γ ≠ 0) (by positivity),
    log_mul rp.ne' (by positivity)] at b
  rw [countLog,eq,center6]
  linarith only [a,b,g]

theorem tiny6 (H : Curved6 Z c h) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 0 < x → x ≤ 1 →
      |countLog Z h m ((x/m)^2) - center6 m - log (1-log x)| ≤ R := by
  obtain ⟨a,f⟩ := tinyLower6 H
  obtain ⟨b,g⟩ := tinyUpper6 H.length H.curvature H.lower
  refine ⟨max 1 (max a b), lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [f,g] with m hm hm'
  intro x hx hx'
  unfold center6
  have p := hm x hx hx'
  unfold center6 at p
  exact abs_le.mpr ⟨by linarith only [p,le_max_left a b,le_max_right 1 (max a b)],
    by linarith only [hm' x hx hx',le_max_right a b,le_max_right 1 (max a b)]⟩
#print axioms tiny6
end ArcCost.Endpoint
end
