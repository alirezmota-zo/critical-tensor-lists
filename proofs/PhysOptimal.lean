import PhysDual
import PhysPrice
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2400000

variable {c D R ε v l x r S B σ τ α β d y : ℝ}

def bStar (c : ℝ) := sqrt (3*c)
lemma bp (hc : 0 < c) : 0 < bStar c := by unfold bStar; positivity
lemma bSq (hc : 0 < c) : (bStar c)^2 = 3*c := Real.sq_sqrt (by positivity)
def localV (c ε : ℝ) := bStar c - ε
def scale (c ε : ℝ) := (log 2+2*ε)/(localV c ε)
def refund (c D ε : ℝ) := payBack c D ε (localV c ε)+ ε
def tilt (c ε : ℝ) := scale c ε*(c-qa c)
def drift (c ε : ℝ) := 2*qa c*scale c ε-tilt c ε
def extra (c ε : ℝ) := 2*bStar c*drift c ε + varPay (-(tilt c ε)) (tilt c ε)

lemma optIdentity (hc : 0 < c) :
    extra c 0 = 4*log 2*c+2*c/3 := by
  have hu : 0 < log 2 := by positivity
  have hb := bp hc
  unfold extra drift varPay tilt scale localV qa
  simp only [mul_zero,add_zero,sub_zero]
  field_simp
  rw [bSq hc]
  ring

lemma optTotal (hc : 0 < c) (D : ℝ) :
    log 2*refund c D 0 + extra c 0 = coeff c D := by
  have hu : 0 < log 2 := by positivity
  rw [optIdentity hc]
  unfold refund payBack localV cubic qa coeff
  simp only [sub_zero,add_zero,bSq hc]
  field_simp
  ring

lemma nearOptimal (hc : 0 < c) (hR : coeff c D < R) :
    ∃ ε : ℝ, 0 < ε ∧ ε < log 2 ∧ 0 < localV c ε ∧
      log 2*refund c D ε < R ∧ log 2*refund c D ε+extra c ε < R := by
  have hb := bp hc
  have h0 : 0 < localV c 0 := by simpa [localV] using hb
  have hu : 0 < log 2 := by positivity
  have h1 : ContinuousAt (fun e => log 2 * refund c D e) 0 := by
    have : ContinuousAt (localV c) 0 := by unfold localV; fun_prop
    unfold refund payBack
    fun_prop (disch := positivity)
  have h2 : ContinuousAt (extra c) 0 := by
    have : ContinuousAt (localV c) 0 := by unfold localV; fun_prop
    unfold extra drift tilt scale varPay
    fun_prop (disch := positivity)
  have f := h1.tendsto.eventually_lt_const (show log 2*refund c D 0 < R by
    rw [←optTotal hc D,optIdentity hc] at hR
    linarith only [hR,hc,mul_pos hu hc])
  have g := (h1.add h2).tendsto.eventually_lt_const
    (show log 2*refund c D 0+extra c 0 < R from (optTotal hc D).trans_lt hR)
  have ok : ∀ᶠ e : ℝ in 𝓝[>] 0, e < log 2 ∧ e < bStar c ∧
      log 2*refund c D e < R ∧ log 2*refund c D e+extra c e < R := by
    have h : ∀ᶠ e : ℝ in 𝓝 0, e < log 2 ∧ e < bStar c ∧
        log 2*refund c D e < R ∧ log 2*refund c D e+extra c e < R :=
      (eventually_lt_nhds hu).and ((eventually_lt_nhds hb).and (f.and g))
    exact h.filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,he,hk,hb',r₁,r₂⟩ := ((eventually_mem_nhdsWithin (s:=Set.Ioi 0) (a:=0)).and ok).exists
  exact ⟨ε,he,hk,sub_pos.mpr hb',r₁,r₂⟩

end ArcCost.Endpoint.MD
end
