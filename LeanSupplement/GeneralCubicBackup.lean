import CritBounds
import CubicWindowScalar
open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000
variable {m : ℕ} {Z c D ε x t w : ℝ}

lemma trimBackupGeneral {B : ℝ} (hB : 1 ≤ B) (hz : 0 < Z) (hc : 0 < c) (hw : 0 < w)
    (hx : 1 ≤ x) (hxm : x ≤ m) (h5 : x^3 ≤ B*(m:ℝ)^2)
    (he : 1/(1+x^2/m) ≤ ε) (he1 : ε ≤ 1) :
    ∃ (C : ℕ) (σ : ℝ) (T : Fin C → ℝ), Backup Z (w*ε) C σ T ∧
      12*σ ≤ c*(w*ε/24)^2 ∧
      (C:ℝ) ≤ ((2*B+2*B^2)*(Z/backupScale w c)+2)*m/sqrt x := by
  have hx' := zero_lt_one.trans_le hx
  have hp := hx'.trans_le hxm
  have he0 : 0 < ε := lt_of_lt_of_le (by positivity) he
  let b := backupScale w c
  have hb : 0 < b := backupScalePos hw hc
  let σ := b * ε^2
  have hs : 0 < σ := by unfold σ; positivity
  have g : (fun y : ℝ => y) Z - (fun y : ℝ => y) 0 ≤ Z := by simp
  obtain ⟨T,hT,f⟩ := U6.monotoneNet hz.le hs continuous_id.continuousOn
    (strictMono_id.strictMonoOn _) g
  refine ⟨_,σ,T,⟨hs,?_,fun j => (hT j).1,?_⟩,?_,?_⟩
  · have b' : b ≤ w/24 := min_le_left _ _
    have g : ε^2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_right he0.le he1
    unfold σ
    linarith only [mul_le_mul b' g (sq_nonneg ε) (by positivity)]
  · intro v hv hZ
    obtain ⟨j,hj,hit⟩ := f v hv hZ
    exact ⟨j,hj,by simp only [id] at hit; linarith only [hit]⟩
  · have b' : b ≤ c*(w/24)^2/12 := min_le_right _ _
    unfold σ
    linarith only [mul_le_mul_of_nonneg_right b' (sq_nonneg ε)]
  · push_cast
    have hsx : sqrt x ≤ x := sqrt_le_iff.mpr ⟨hx'.le, by nlinarith only [hx]⟩
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ Z/σ by positivity)
    have ep : (0:ℝ) < 1/(1+x^2/m) := by positivity
    have e : Z/σ ≤ Z/b*(1+x^2/m)^2 := by
      calc
        _ ≤ Z/(b*(1/(1+x^2/m))^2) := div_le_div_of_nonneg_left hz.le (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ep.le he 2) hb.le)
        _ = _ := by field_simp
    have hceil' : (⌈Z/σ⌉₊:ℝ) < Z/b*(1+x^2/m)^2+1 :=
      hceil.trans_le (by linarith only [e])
    change (⌈Z/σ⌉₊:ℝ)+1 ≤ ((2*B+2*B^2)*(Z/b)+2)*m/sqrt x
    rw [le_div_iff₀ (sqrt_pos_of_pos hx')]
    linarith only [mul_le_mul_of_nonneg_right hceil'.le (sqrt_nonneg x),
      mul_le_mul_of_nonneg_left (CriticalCubicWindow.backup_cubic (hx.trans hxm) hx hB h5)
        (show 0 ≤ Z/b by positivity),hsx,hxm]

end ArcCost.Endpoint.MD
end

