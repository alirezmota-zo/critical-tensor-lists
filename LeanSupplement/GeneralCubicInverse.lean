import GeneralCubicUniform
import CubicInverseScalar
open Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
open CriticalCubicInverse
set_option maxHeartbeats 2300000

theorem inverseGeneralCubic {B : ℝ} (hB : 1 ≤ B) (p : Physical)
    {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2) :
    ∃ C S₀ : ℝ, 0 < C ∧ 0 < S₀ ∧ ∀ᶠ m : ℕ in atTop,
      ∀ L : ℕ → ℕ, 0 < L m → S₀ ≤ loss6 L m → (loss6 L m)^3 ≤ B*(m:ℝ)^2 →
      |rate6 p.c6*(m*sqrt (p.E6 a b L m))-loss6 L m
        - (coeff p.c6 (physicalD p))/(rate6 p.c6)^2*(loss6 L m)^2/m
        + log (loss6 L m/rate6 p.c6)/2| ≤ C := by
  let r := rate6 p.c6
  let g := coeff p.c6 (physicalD p)
  have hr : 0 < r := rate6_pos p.c6_pos
  have hg : 0 < g := positive p hk
  have ha : 0 < A1 r g := by unfold A1; positivity
  let δ := 1/(4*A1 r g)
  have hd : 0 < δ := by unfold δ; positivity
  have hB' : 1 ≤ cubeBound r B := le_max_left _ _
  obtain ⟨M,hM,count⟩ := critUniformGeneral hB' p hk
  have hdiff : 0 ≤ diffBound r g B := by unfold diffBound A1 A2; positivity
  let J := M+g*diffBound r g B+1
  have hJ : 0 < J := by unfold J; positivity
  let S₀ := max 1 (max (2*r) (max (J^2) ((4*A2 r)^2)))
  have hS₀ : 0 < S₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨J,S₀,hJ,hS₀,?_⟩
  filter_upwards [eventually_gt_atTop 0,Refined.thinGeneral (B:=B) hd,count] with m hm thin cnt
  intro L hl hS hcube
  let s := loss6 L m
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hs : 1 ≤ s := (le_max_left _ _).trans hS
  have hsr : 2*r ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hS)
  have hsJ : J^2 ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hS))
  have hlarge : (4*A2 r)^2 ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hS))
  have hsmall : 4*A1 r g*(s/m) ≤ 1 := by
    have h := thin s hs hcube
    unfold δ at h
    have h' := (le_div_iff₀ (show 0 < 4*A1 r g by positivity)).mp h
    simpa [mul_comm] using h'
  let base := s + A1 r g*s^2/m-log (s/r)/2
  have probe (j : ℝ) (hj : j^2 ≤ s) :
      (r*(m*sqrt (p.E6 a b L m))-base ≤ j ↔
        loss6 L m ≤ center6 m-countLog p.Z p.h m ((X r g s m j/m)^2)) ∧
      |countLog p.Z p.h m ((X r g s m j/m)^2)-log (L m)+j| ≤ M+g*diffBound r g B+1/2 := by
    let x := X r g s m j
    obtain ⟨hx,hxc,hxd,hxl⟩ := probeBounds hr hg.le hm' hs hB hcube hj hsr hsmall hlarge
    have xp := zero_lt_one.trans_le hx
    have he : r*x=base+j := by
      unfold x X base
      field_simp
    have inv : (m:ℝ)*sqrt (p.E6 a b L m) ≤ x ↔
        loss6 L m ≤ center6 m-countLog p.Z p.h m ((x/m)^2) := by
      rw [mul_comm]
      simpa only [div_one,mul_one] using p.invert6 H hm hl xp (show (0:ℝ)<1 from zero_lt_one)
    constructor
    · rw [← inv]
      constructor
      · intro hh
        apply (mul_le_mul_iff_right₀ hr).mp
        rw [he]
        linarith only [hh]
      · intro hh
        have h := mul_le_mul_of_nonneg_left hh hr.le
        rw [he] at h
        linarith only [h]
    · have hcnt := cnt x hx hxc
      have herr := abs_le.mp hcnt
      have herr' := abs_le.mp hxd
      have hlog := abs_le.mp hxl
      have hdl := mul_le_mul_of_nonneg_left herr'.1 hg.le
      have hdu := mul_le_mul_of_nonneg_left herr'.2 hg.le
      unfold Wide.err at herr
      change -M ≤ countLog p.Z p.h m ((x/m)^2)-center6 m+1/2*log x+r*x-g*(x^2/m) ∧ countLog p.Z p.h m ((x/m)^2)-center6 m+1/2*log x+r*x-g*(x^2/m) ≤ M at herr
      change -1 ≤ log x-log (s/r) ∧ log x-log (s/r) ≤ 1 at hlog
      change |countLog p.Z p.h m ((x/m)^2) - log (L m)+j| ≤ _
      have hs' : s=center6 m-log (L m) := rfl
      have he' : r*x=s+(g/r^2)*s^2/m-log (s/r)/2+j := by
        unfold base A1 at he
        exact he
      have hdif : g*((x^2-(s/r)^2)/m) = g*x^2/m-(g/r^2)*s^2/m := by ring
      rw [hdif] at hdl hdu
      rw [show g*x^2/(m:ℝ)=g*(x^2/m) by ring] at hdl hdu
      apply abs_le.mpr
      constructor <;> linarith only [herr.1,herr.2,hdl,hdu,hlog.1,hlog.2,hs',he']
  have pplus := probe J hsJ
  have pminus := probe (-J) (by simpa using hsJ)
  have hupper : loss6 L m ≤ center6 m-countLog p.Z p.h m ((X r g s m J/m)^2) := by
    unfold loss6
    have h := (abs_le.mp pplus.2).2
    unfold J at h
    linarith only [h]
  have hlower : ¬ loss6 L m ≤ center6 m-countLog p.Z p.h m ((X r g s m (-J)/m)^2) := by
    unfold loss6
    have h := (abs_le.mp pminus.2).1
    unfold J at h
    linarith only [h]
  have hi := pplus.1.mpr hupper
  have lo := lt_of_not_ge (fun h => hlower (pminus.1.mp h))
  change |r*(m*sqrt (p.E6 a b L m))-s - (g/r^2)*s^2/m + log (s/r)/2| ≤ J
  unfold base A1 at hi lo
  exact abs_le.mpr ⟨by linarith only [lo.le],by linarith only [hi]⟩

#print axioms inverseGeneralCubic
end ArcCost.Endpoint.MD
end
