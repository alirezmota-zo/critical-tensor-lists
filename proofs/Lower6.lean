import LowerParam6
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
set_option maxHeartbeats 1400000
variable {Z c ε : ℝ} {h : ℝ → ℝ}

/-- The square-root prefactor is uniform down to any positive cap.
For very small x one can also test several disjoint price ranges. -/
theorem nearCriticalLower (H : Curved6 Z c h) (he : 0 < ε) :
    ∃ t R : ℝ, 0 < t ∧ ∀ m : ℕ, 0 < m → ∀ x : ℝ, 0 < x → x ≤ t*m →
      m*log 4 + (1/2)*log m - (rate6 c+ε)*x - R ≤ countLog Z h m ((x/m)^2) := by
  obtain ⟨a,b,lam,γ,t,ha,hb,hg,ht,hp,coef,trial⟩ := optimized6 H he
  obtain ⟨K,hk,F⟩ := dense6 ha hb hg
  refine ⟨t,log 2+log K,ht,?_⟩
  intro m hm x hx hxm
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨N,hn,hn',hs⟩ := gridCard6 hm
  obtain ⟨L,i,⟨C⟩,eq⟩ := Nat.sInf_mem (min6 hm H (show 0 < (x/m)^2 by positivity))
  have tr : b/t ≤ b*(m/x) := by
    field_simp
    linarith only [hxm]
  have z := manyPrices6 C H.length ha hb hk hn hmr hx hp
    (F hn' (div_pos hmr hx)) (fun q hq => trial q (tr.trans hq))
  rw [coef] at z
  rw [countLog,eq]
  linarith only [z,hs]

#print axioms nearCriticalLower
end ArcCost.Endpoint
end
