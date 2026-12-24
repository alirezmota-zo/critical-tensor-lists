import U6

/-! Adapt the scale mesh to the actual spare price.
For x=mD≥1 the map u↦u/(b+|u|), u=vw−D, b=√x/m,
gives a net of size O(m/√x). The price also covers the other allocation
on this same net. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint
namespace U6
set_option maxHeartbeats 1800000

variable {Z b v D t w R u y x : ℝ} {m : ℕ}

/-- An increasing coordinate with bounded range gives a finite one-sided net. -/
lemma monotoneNet {f : ℝ → ℝ} {s L : ℝ}
    (hz : 0 ≤ Z) (hs : 0 < s) (hf : ContinuousOn f (Set.Icc 0 Z))
    (hm : StrictMonoOn f (Set.Icc 0 Z)) (hg : f Z - f 0 ≤ L) :
    ∃ T : Fin (⌈L/s⌉₊ + 1) → ℝ,
      (∀ j, T j ∈ Set.Icc 0 Z) ∧
      ∀ w : ℝ, 0 ≤ w → w ≤ Z → ∃ j, T j ≤ w ∧ f w - f (T j) ≤ s := by
  let val (j : Fin (⌈L/s⌉₊ + 1)) := min (f Z) (f 0 + j.val*s)
  have h0 : (0:ℝ) ∈ Set.Icc 0 Z := ⟨le_rfl,hz⟩
  have hZ : Z ∈ Set.Icc 0 Z := ⟨hz,le_rfl⟩
  have hval (j : Fin (⌈L/s⌉₊ + 1)) :
      ∃ t ∈ Set.Icc (0:ℝ) Z, f t = val j := by
    apply intermediate_value_Icc hz hf
    exact ⟨le_min (hm.monotoneOn h0 hZ hz) (le_add_of_nonneg_right (by positivity)),
      min_le_left _ _⟩
  choose T hT ht using hval
  refine ⟨T,hT,?_⟩
  intro w hw hW
  have hw' : w ∈ Set.Icc (0:ℝ) Z := ⟨hw,hW⟩
  let a := (f w-f 0)/s
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (hm.monotoneOn h0 hw' hw)) hs.le
  have hmax := hm.monotoneOn hw' hZ hW
  have hlen : a ≤ L/s :=
    div_le_div_of_nonneg_right (by linarith only [hmax,hg]) hs.le
  let j : Fin (⌈L/s⌉₊ + 1) :=
    ⟨⌊a⌋₊,Nat.lt_succ_of_le (by exact_mod_cast (Nat.floor_le ha).trans (hlen.trans (Nat.le_ceil _)))⟩
  have hlo : (j.val:ℝ)*s ≤ f w-f 0 := (le_div_iff₀ hs).mp (Nat.floor_le ha)
  have hup : f w-f 0 ≤ ((j.val:ℝ)+1)*s := (div_le_iff₀ hs).mp (Nat.lt_floor_add_one a).le
  have he : f (T j) = f 0 + j.val*s := (ht j).trans
    (min_eq_right (by linarith only [hlo,hmax]))
  refine ⟨j,?_,by linarith only [he,hup]⟩
  by_contra! hbad
  linarith only [hm hw' (hT j) hbad,hlo,he]

def stretch (b u : ℝ) := u / (b + |u|)

lemma stretchDiff (hb : 0 < b) (h : u ≤ y) :
    b*(y-u) ≤ (stretch b y - stretch b u)*(b+|u|)*(b+|y|) := by
  have hcross : u*|y| ≤ y*|u| := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu,abs_of_nonneg (hu.trans h),mul_comm]
    · rcases le_total 0 y with hy | hy
      · exact (mul_nonpos_of_nonpos_of_nonneg hu (abs_nonneg _)).trans
          (mul_nonneg hy (abs_nonneg _))
      · rw [abs_of_nonpos hu,abs_of_nonpos hy]
        linarith
  unfold stretch
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity),
    mul_right_comm (y/(b+|y|)),div_mul_cancel₀ _ (by positivity)]
  linarith only [hcross]

lemma stretchMono (hb : 0 < b) : StrictMono (stretch b) := by
  intro u y h
  have ht := (mul_pos hb (sub_pos.mpr h)).trans_le (stretchDiff hb h.le)
  exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left ht (by positivity))
    (by positivity))

lemma stretchBounds (hb : 0 < b) (u : ℝ) : -1 ≤ stretch b u ∧ stretch b u ≤ 1 := by
  unfold stretch
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith [le_abs_self u,neg_le_abs u]

def meshConst (Z v : ℝ) := 2 + v*Z + 36*(1+v)/v

lemma meshConst_pos (hz : 0 ≤ Z) (hv : 0 < v) : 0 < meshConst Z v := by
  unfold meshConst
  positivity

lemma stretchDistance (hz : 0 ≤ Z) (hv : 0 < v) (hb : 0 < b)
    (hb' : b ≤ 1) (hd : 0 ≤ D) (hd' : D ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ w) (hw : w ≤ Z)
    (hdiff : stretch b (v*w-D) - stretch b (v*t-D) ≤ b / meshConst Z v) :
    36*(1+v)*(w-t) ≤ (b+|v*t-D|)^2 := by
  have hc := meshConst_pos hz hv
  have hy : v*t-D ≤ v*w-D := by linarith only [mul_le_mul_of_nonneg_left ht' hv.le]
  have hdiff' : b*((v*w-D)-(v*t-D)) ≤
      b / meshConst Z v * (b+|v*t-D|)*(b+|v*w-D|) :=
    (stretchDiff hb hy).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdiff (by positivity)) (by positivity)
  have hsmall : v*(w-t)*meshConst Z v ≤ (b+|v*t-D|)*(b+|v*w-D|) := by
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
  linarith only [hsmall,he,
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ b+|v*t-D|),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg hv.le (sub_nonneg.mpr ht'))]


def radius (m : ℕ) (v D t : ℝ) := (t/m+(D-v*t)^2)/9

def ScaleNet (m n : ℕ) (v D Z : ℝ) : Prop :=
  ∃ T : Fin n → ℝ,
    (∀ j, T j ∈ Set.Icc 0 Z) ∧
    ∀ w : ℝ, 0 ≤ w → w ≤ Z → ∃ j, T j ≤ w ∧ w ≤ T j + radius m v D (T j)

lemma stretchRadius (hm : (0:ℝ) < m) (hv : 0 < v)
    (hb : 1 / (m:ℝ) ≤ b) (he : b^2 = D/m) (ht : 0 ≤ t)
    (hd : 36*(1+v)*(w-t) ≤ (b+|v*t-D|)^2) :
    w ≤ t + radius m v D t := by
  have hsq : (1/(m:ℝ))^2 ≤ b^2 := pow_le_pow_left₀ (by positivity) hb _
  have ht' : b^2 ≤ 2*v*(t/m)+(D-v*t)^2 := by
    have h := sq_nonneg ((D-v*t)-1/(m:ℝ))
    simp only [div_eq_mul_inv] at h he hsq ⊢
    linarith only [hsq,h,he]
  have hu : (b+|v*t-D|)^2 ≤ 2*b^2+2*(D-v*t)^2 := by
    linarith only [sq_nonneg (b-|v*t-D|),sq_abs (v*t-D)]
  have hr : 36*(1+v)*(w-t) ≤ 36*(1+v)*radius m v D t := by
    unfold radius
    linarith only [hd,hu,ht',mul_nonneg hv.le (sq_nonneg (D-v*t)),
      (show 0 ≤ t/m by positivity)]
  exact sub_le_iff_le_add'.mp (le_of_mul_le_mul_left hr (by positivity))

/-- A single list of scales works for both the ordinary and exceptional allocations. -/
theorem adaptiveMesh (hz : 0 ≤ Z) (hv : 0 < v) (hx : 1 ≤ x) (hxm : x ≤ m) :
    ∃ n : ℕ, (n:ℝ) ≤ (2*meshConst Z v+2)*m/sqrt x ∧
      ScaleNet m n v (x/m) Z := by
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
  have hc := meshConst_pos hz hv
  obtain ⟨T,hT,net⟩ := monotoneNet hz (div_pos hb hc) hf.continuousOn
    (hmono.strictMonoOn _) hg
  refine ⟨_,?_,T,hT,?_⟩
  · push_cast
    have ht := Nat.ceil_lt_add_one (show 0 ≤ 2/(b/meshConst Z v) by positivity)
    apply le_of_mul_le_mul_right _ hb
    have heq : (2*meshConst Z v+2)*m/sqrt x*b = 2*meshConst Z v+2 := by
      unfold b
      field_simp
    rw [heq]
    have hy := mul_le_mul_of_nonneg_right ht.le hb.le
    rw [add_mul,div_div_eq_mul_div,div_mul_cancel₀ _ hb.ne'] at hy
    rw [div_div_eq_mul_div]
    linarith only [hy,hb']
  · intro w hw hw'
    obtain ⟨j,hj,hjump⟩ := net w hw hw'
    exact ⟨j,hj,stretchRadius hm hv hlo he (hT j).1
      (stretchDistance hz hv hb hb' hD hD' (hT j).1 hj hw' hjump)⟩

#print axioms adaptiveMesh
end U6
end ArcCost.Endpoint
