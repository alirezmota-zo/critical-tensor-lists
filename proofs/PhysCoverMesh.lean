import PhysCoverCost
/-! A Lipschitz-adjusted version of the adaptive R6 mesh. -/
open Real Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000

variable {m K : ℕ} {Z c D ε J x t w : ℝ} {h : ℝ → ℝ}


open U6
variable {b L v : ℝ}

def BentNet (m n : ℕ) (v d Z L : ℝ) : Prop :=
  ∃ T : Fin n → ℝ, (∀ j, T j ∈ Set.Icc 0 Z) ∧
    ∀ w : ℝ, 0 ≤ w → w ≤ Z → ∃ j, T j ≤ w ∧ L*(w-T j) ≤ U6.radius m v d (T j)

private lemma bentStretch (hL : 1 ≤ L) (hz : 0 ≤ Z) (hv : 0 < v) (hb : 0 < b)
    (hb' : b ≤ 1) (hd : 0 ≤ D) (hd' : D ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ w) (hw : w ≤ Z)
    (hdiff : stretch b (v*w-D) - stretch b (v*t-D) ≤ b / (L*meshConst Z v)) :
    36*(1+v)*((t+L*(w-t))-t) ≤ (b+|v*t-D|)^2 := by
  have hc := mul_pos (zero_lt_one.trans_le hL) (meshConst_pos hz hv)
  have hy : v*t-D ≤ v*w-D := by linarith only [mul_le_mul_of_nonneg_left ht' hv.le]
  have hdiff' : b*((v*w-D)-(v*t-D)) ≤
      b / (L*meshConst Z v) * (b+|v*t-D|)*(b+|v*w-D|) :=
    (stretchDiff hb hy).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdiff (by positivity)) (by positivity)
  have hsmall : L*(v*(w-t)*meshConst Z v) ≤ (b+|v*t-D|)*(b+|v*w-D|) := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hc] at hdiff'
    apply le_of_mul_le_mul_left _ hb
    linarith only [hdiff']
  have h1 : |v*w-D| ≤ |v*t-D|+v*(w-t) := by
    have hx := abs_add_le (v*t-D) (v*(w-t))
    rw [abs_of_nonneg (show 0 ≤ v*(w-t) from mul_nonneg hv.le (sub_nonneg.mpr ht'))] at hx
    linarith only [hx,show |v*t-D+v*(w-t)| = |v*w-D| by congr 1; ring]
  have h2 : b+|v*t-D| ≤ 2+v*Z := by
    have hmax : |v*t-D| ≤ 1+v*Z := abs_le.mpr
      ⟨by linarith [mul_nonneg hv.le ht,mul_nonneg hv.le hz],
       by linarith [mul_le_mul_of_nonneg_left (ht'.trans hw) hv.le]⟩
    linarith
  have he : v*(w-t)*meshConst Z v =
      v*(w-t)*(2+v*Z) + 36*(1+v)*(w-t) := by
    unfold meshConst
    field_simp
  have dwt := sub_nonneg.mpr ht'
  linarith only [hsmall,congrArg (fun z : ℝ => L*z) he,
    mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ v*(w-t)*(2+v*Z)),
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ b+|v*t-D|),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg hv.le (sub_nonneg.mpr ht'))]


theorem bentMesh (hL : 1 ≤ L) (hz : 0 ≤ Z) (hv : 0 < v) (hx : 1 ≤ x) (hxm : x ≤ m) :
    ∃ n : ℕ, (n:ℝ) ≤ (2*(L*meshConst Z v)+2)*m/sqrt x ∧
      BentNet m n v (x/m) Z L := by
  let D := x/m
  let b := sqrt x / m
  have hx' : 0 < x := by linarith
  have hm : (0:ℝ) < m := hx'.trans_le hxm
  have hD : 0 ≤ D := by unfold D; positivity
  have hD' : D ≤ 1 := (div_le_one hm).mpr hxm
  have hb : 0 < b := by unfold b; positivity
  have he : b^2 = D/m := by
    unfold b D
    rw [div_pow,sq_sqrt hx'.le]
    field_simp
  have hb' : b ≤ 1 := by
    have ht : b^2 ≤ 1 := he.le.trans ((div_le_iff₀ hm).mpr (by linarith))
    nlinarith
  have hlo : 1/(m:ℝ) ≤ b := div_le_div_of_nonneg_right (one_le_sqrt.mpr hx) hm.le
  let f (t : ℝ) := stretch b (v*t-D)
  have hf : Continuous f := by
    unfold f stretch
    exact (by fun_prop : Continuous (fun t : ℝ => v*t-D)).div
      (by fun_prop) (fun _ => by positivity)
  have hmono : StrictMono f :=
    (stretchMono hb).comp (show StrictMono (fun t : ℝ => v*t-D) from
      fun _ _ h => sub_lt_sub_right (mul_lt_mul_of_pos_left h hv) _)
  have hg : f Z - f 0 ≤ 2 := by
    unfold f
    linarith only [(stretchBounds hb (v*Z-D)).2,(stretchBounds hb (v*0-D)).1]
  have hc := mul_pos (zero_lt_one.trans_le hL) (meshConst_pos hz hv)
  obtain ⟨T,hT,net⟩ := monotoneNet hz (div_pos hb hc) hf.continuousOn
    (hmono.strictMonoOn _) hg
  refine ⟨_,?_,T,hT,?_⟩
  · push_cast
    have ht := Nat.ceil_lt_add_one (show 0 ≤ 2/(b/(L*meshConst Z v)) by positivity)
    apply le_of_mul_le_mul_right _ hb
    have heq : (2*(L*meshConst Z v)+2)*m/sqrt x*b = 2*(L*meshConst Z v)+2 := by
      unfold b
      field_simp
    rw [heq]
    have hy := mul_le_mul_of_nonneg_right ht.le hb.le
    rw [add_mul,div_div_eq_mul_div,div_mul_cancel₀ _ hb.ne'] at hy
    rw [div_div_eq_mul_div]
    linarith only [hy,hb']
  · intro w hw hw'
    obtain ⟨j,hj,hjump⟩ := net w hw hw'
    have hd := bentStretch hL hz hv hb hb' hD hD' (hT j).1 hj hw' hjump
    have e := stretchRadius hm hv hlo he (hT j).1 hd
    exact ⟨j,hj,le_of_add_le_add_left e⟩

structure Backup (Z w₀ : ℝ) (C : ℕ) (σ : ℝ) (T : Fin C → ℝ) : Prop where
  pos : 0 < σ
  close : σ ≤ w₀/24
  nonneg : ∀ i, 0 ≤ T i
  hit : ∀ w : ℝ, 0 ≤ w → w ≤ Z → ∃ j, T j ≤ w ∧ w ≤ T j+σ

lemma backup_exists {w₀ : ℝ} (hz : 0 < Z) (hc : 0 < c) (hw : 0 < w₀) :
    ∃ (C : ℕ) (σ : ℝ) (T : Fin C → ℝ), Backup Z w₀ C σ T ∧ 12*σ ≤ c*(w₀/24)^2 := by
  let σ := min (w₀/24) (c*(w₀/24)^2/12)
  have hs : 0 < σ := by unfold σ; positivity
  have g : (fun y : ℝ => y) Z - (fun y : ℝ => y) 0 ≤ Z := by simp
  obtain ⟨T,hT,f⟩ := monotoneNet hz.le hs continuous_id.continuousOn
    (strictMono_id.strictMonoOn _) g
  refine ⟨_,σ,T,⟨hs,min_le_left _ _,fun j => (hT j).1,?_⟩,?_⟩
  · intro v hv hZ
    obtain ⟨j,hj,hit⟩ := f v hv hZ
    exact ⟨j,hj,by simp only [id] at hit; linarith only [hit]⟩
  · have hσ : σ ≤ c*(w₀/24)^2/12 := min_le_right _ _
    linarith only [hσ]

namespace GridParams

def netFactor (Z c D : ℝ) :=
  scaleLip c D Z * meshBound6 (2*Z) (sqrt (qa c)) (sqrt (3*c))

variable (p : GridParams c D ε)
include p

lemma lip_one (hz : 0 < Z) : 1 ≤ scaleLip c D Z := by
  have ha := p.ha
  have hq : 0 ≤ quartic c D := le_trans (by positivity) p.quartic_lo
  exact bendLip_one p.hk.le hq hz.le

lemma net_exists (hz : 0 < Z) (hm : room m c D ε x)
    (a : GridTicket m c D ε J x) :
    ∃ n : ℕ, (n:ℝ) ≤ netFactor Z c D*m/sqrt x ∧
      BentNet m n (pace a) (x/m) (2*Z) (scaleLip c D Z) := by
  have low : sqrt (qa c) ≤ pace a := p.speed_lower hm.1 _ _
  have high : pace a ≤ sqrt (3*c) := min_le_left _ _
  have ap := sqrt_pos_of_pos p.ha
  have l := p.lip_one hz
  obtain ⟨n,b,net⟩ := bentMesh l (by positivity : 0 ≤ 2*Z)
    (ap.trans_le low) hm.2.1 hm.2.2.1
  refine ⟨n,b.trans ?_,net⟩
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold netFactor
  linarith only [mul_le_mul_of_nonneg_left (fixedMesh6 (by positivity : 0 < 2*Z) ap
    low high) (zero_le_one.trans l),l]


lemma map_nonneg (ht : 0 ≤ t) : 0 ≤ scaleBend c D t :=
  bend_nonneg p.ha.le p.hk.le p.quartic_lo ht

lemma map_mono (ht : 0 ≤ t) (hw : t ≤ w) : scaleBend c D t ≤ scaleBend c D w :=
  (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hw) (by norm_num) : 0 ≤ (w-t)/2)).trans
    (bend_mono p.ha.le p.hk.le p.quartic_lo ht hw)

lemma map_high {j y ρ : ℝ} (ht : 0 ≤ t) (hj : 0 ≤ j)
    (hy : 0 ≤ y ∧ y ≤ 2*Z) (hit : y ≤ (j+1)*w) (hw : t ≤ w)
    (hr : scaleLip c D Z*(w-t) ≤ ρ) :
    scaleBend c D y ≤ scaleBend c D ((j+1)*t)+(j+1)*ρ := by
  have h : y ≤ (j+1)*t+(j+1)*(w-t) := by linarith only [hit]
  have z := bend_hit p.ha.le p.hk.le p.quartic_lo (by positivity : 0 ≤ (j+1)*t)
    hy.1 hy.2 (mul_nonneg (by positivity) (sub_nonneg.mpr hw)) h
  apply z.trans
  apply add_le_add le_rfl
  change scaleLip c D Z*((j+1)*(w-t)) ≤ _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

end GridParams

end ArcCost.Endpoint.MD
end
