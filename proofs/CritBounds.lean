import CritCommon
/-! The fine-width parameter may shrink like 1/(1+x²/m); its backup
net remains within the per-ticket budget throughout x⁵ ≤ m³. -/
open Real Filter Topology Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000
variable {m : ℕ} {Z c D ε x t w : ℝ}

/-- Uniform smallness for a whole interval, with an explicit dimension threshold. -/
lemma critSmall {M : ℝ} (ht : 0 < t) (hM : 1 ≤ M)
    (hMt : 1/(t/2)^5 ≤ M) (hx : 1 ≤ x) (h5 : x^5 ≤ M^3) :
    (x/M)*(1+x^2/M) ≤ t := by
  have hp := zero_lt_one.trans_le hM
  have ht' : 0 < t/2 := by positivity
  have h : 1 ≤ (t/2)^5 * M := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hMt
  have sm (y : ℝ) (hy : y^5 * M ≤ 1) : y ≤ t/2 := by
    by_contra! gt
    exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ gt ht'.le
      (by decide : 5 ≠ (0:ℕ))) hp).not_ge (hy.trans h)
  have h1 : x/M ≤ t/2 := by
    apply sm
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    calc
      x^5 * M ≤ M^3 * M := mul_le_mul_of_nonneg_right h5 hp.le
      _ ≤ M^5 := by
        rw [show M^5=M^3*M*M by ring]
        exact le_mul_of_one_le_right (by positivity) hM
  have h2 : x^3/M^2 ≤ t/2 := by
    apply sm
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    have hx' := zero_lt_one.trans_le hx
    calc
      (x^3)^5 * M = (x^5)^3 * M := by ring
      _ ≤ (M^3)^3 * M := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) h5 3) hp.le
      _ = (M^2)^5 := by ring
  have e : (x/M)*(1+x^2/M)=x/M + x^3/M^2 := by field_simp
  linarith only [e,h1,h2]

lemma critBackupScale {M : ℝ} (hx : 1 ≤ x) (hxm : x ≤ M)
    (h5 : x^5 ≤ M^3) :
    (1+x^2/M)^2 * sqrt x ≤ 4*M := by
  have hx' := zero_lt_one.trans_le hx
  have hp := hx'.trans_le hxm
  have hs : sqrt x ≤ x := sqrt_le_iff.mpr ⟨hx'.le, by nlinarith only [hx]⟩
  have bound : (x^2/M)^2 * sqrt x ≤ M := by
    refine le_trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) ?_
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h5]
  have diff : (1+x^2/M)^2 ≤ 2 + 2*(x^2/M)^2 := by
    linarith only [sq_nonneg (1-x^2/M)]
  linarith only [mul_le_mul_of_nonneg_right diff (sqrt_nonneg x),bound,hs,hxm]

namespace GridParams
variable (p : GridParams c D ε)
include p

lemma trimFine (hw : 0 < w) (hf : Fine c D 1 w) (he : ε ≤ 1)
    (ht : t ≤ w*ε) : Fine c D ε t := by
  have h := p.he
  have hk := p.hk
  have ht' := ht.trans (mul_le_of_le_one_right hw.le he)
  have h3 := mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 3*cubic c D)
  refine ⟨ht'.trans hf.unit,h3.trans hf.cubicSmall,h3.trans hf.cubicTiny,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left ht p.rem4_pos.le,
      mul_le_mul_of_nonneg_right hf.fourth h.le]
  · have hc : marginConst c D ε * ε ≤ marginConst c D 1 := by
      let B := 13*cubic c D/qa c
      have ha := p.ha
      have b : 0 ≤ B := by unfold B; positivity
      change (B+2*B^2/ε+ε/2)*ε ≤ B+2*B^2/1+1/2
      rw [add_mul,add_mul,div_mul_cancel₀ _ h.ne']
      linarith only [mul_le_of_le_one_right b he,pow_le_pow_left₀ h.le he 2]
    linarith only [mul_le_mul_of_nonneg_left ht p.margin_pos.le,
      mul_le_mul_of_nonneg_right hc hw.le,hf.margin]

end GridParams

def backupScale (w c : ℝ) := min (w/24) (c*(w/24)^2/12)

lemma backupScalePos (hw : 0 < w) (hc : 0 < c) : 0 < backupScale w c := by
  unfold backupScale
  positivity

lemma trimBackup (hz : 0 < Z) (hc : 0 < c) (hw : 0 < w)
    (hx : 1 ≤ x) (hxm : x ≤ m) (h5 : x^5 ≤ (m:ℝ)^3)
    (he : ε = 1/(1+x^2/m)) :
    ∃ (C : ℕ) (σ : ℝ) (T : Fin C → ℝ), Backup Z (w*ε) C σ T ∧
      12*σ ≤ c*(w*ε/24)^2 ∧
      (C:ℝ) ≤ (4*(Z/backupScale w c)+2)*m/sqrt x := by
  have hx' := zero_lt_one.trans_le hx
  have hp := hx'.trans_le hxm
  have he0 : 0 < ε := by rw [he]; positivity
  have he1 : ε ≤ 1 := by
    rw [he]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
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
    have e : Z/σ = Z/b*(1+x^2/m)^2 := by
      unfold σ
      rw [he]
      field_simp
    have hceil' : (⌈Z/σ⌉₊:ℝ) < Z/b*(1+x^2/m)^2+1 :=
      hceil.trans_eq (congrArg (fun y : ℝ => y+1) e)
    change (⌈Z/σ⌉₊:ℝ)+1 ≤ (4*(Z/b)+2)*m/sqrt x
    rw [le_div_iff₀ (sqrt_pos_of_pos hx')]
    linarith only [mul_le_mul_of_nonneg_right hceil'.le (sqrt_nonneg x),
      mul_le_mul_of_nonneg_left (critBackupScale hx hxm h5)
        (show 0 ≤ Z/b by positivity),hsx,hxm]

end ArcCost.Endpoint.MD
end

