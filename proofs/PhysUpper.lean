import PhysBound
import PhysSum
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2500000
variable {c D Z R C J x : ℝ} {m : ℕ} {h : ℝ → ℝ}

lemma fromCover (hm : 0 < m) (hz : 0 < Z) (hC : 0 < C) (hJ : 0 < J) (hx : 1 ≤ x)
    {L : Type} [i : Fintype L] (cov : Nonempty (Cover m L Z ((x/m)^2) h))
    (H : (Fintype.card L:ℝ) ≤
      (C / sqrt m * exp (m*log 4-rate6 c*x+R*(x^2/m))) * (J*m/sqrt x)) :
    Wide.err Z h c m x ≤ log (C*J) + R*(x^2/m) := by
  have hp : 0 < (m:ℝ) := by positivity
  have xp := zero_lt_one.trans_le hx
  have mem : Fintype.card L ∈ sizes Z h m ((x/m)^2) := ⟨L,i,cov,rfl⟩
  have pos : 0 < (↑(sInf (sizes Z h m ((x/m)^2))) : ℝ) := by
    obtain ⟨J,j,⟨D⟩,he⟩ := Nat.sInf_mem (Set.nonempty_of_mem mem)
    obtain ⟨l,_⟩ := D.covers (fun _ => 0) (fun _ => ⟨le_rfl,hz.le⟩)
    have : Nonempty J := ⟨l⟩
    rw [he]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  have logged := log_le_log pos ((Nat.cast_le.mpr (Nat.sInf_le mem)).trans H)
  have T : C / sqrt m * exp (m*log 4-rate6 c*x+R*(x^2/m)) * (J*m/sqrt x) =
      C*J * (sqrt m/sqrt x) * exp (m*log 4-rate6 c*x+R*(x^2/m)) := by
    field_simp
    nlinarith only [sq_sqrt hp.le]
  rw [T,log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul (by positivity)
     (by positivity),log_div (by positivity) (by positivity),log_sqrt hp.le,log_sqrt xp.le] at logged
  unfold Wide.err countLog center6
  linarith only [logged]

theorem upperBound (hZ : 0 < Z) (hc : 0 < c) (hd : 0 < D)
    (ha : 0 < qa c) (ha' : qa c < c/2) (hk : 0 < cubic c D) (net : UpperNet Z c D h)
    {X : ℕ → ℝ} (g : Regime X) (hR : coeff c D < R) :
    ∀ᶠ m : ℕ in atTop, dev Z h c m (X m) ≤ R := by
  obtain ⟨r,hr,hr'⟩ := exists_between hR
  obtain ⟨ε,he,hu,hl,hb,hs⟩ := nearOptimal hc hr
  have p : Fit c D ε r := ⟨⟨hc,hd,ha,ha',hk,he⟩,hu,hl,hb,hs⟩
  have tp : 0 < tilt c ε := mul_pos p.scPos p.toGridParams.ca
  have rp : 0 < βRare c ε := mul_pos p.toGridParams.ca p.rarePos
  let δ := (R-r)/2
  have dp : 0 < δ := by unfold δ; linarith
  obtain ⟨a,J,hA,hJ,cover⟩ := net ε he
  obtain ⟨t,C,ht,hC,bound⟩ := sumBound (α:=-(tilt c ε)) (α':=αRare c ε) tp rp he dp
  have big := g.large.const_mul_atTop dp
  filter_upwards [g.positive,g.inBand hA,g.inBand ht,cover,bound,p.ready g,p.reserve g hJ,
    big.eventually (eventually_ge_atTop (log (C*J))),eventually_gt_atTop 0] with
      m hx hxA hxt cv bm ready res bigm hm
  obtain ⟨L,i,hcov,cost⟩ := cv (X m) hx hxA
  have dom := p.admissible ready hm hx res
  have sum := bm (X m) hx hxt c D ε J r _ dom
  have xp := zero_lt_one.trans_le hx
  have f := fromCover hm hZ hC hJ hx hcov
    (cost.trans (mul_le_mul_of_nonneg_right sum (by positivity)))
  unfold dev
  rw [div_le_iff₀ (by positivity : 0 < (X m)^2/m)]
  change log (C*J) ≤ δ*((X m)^2/m) at bigm
  unfold δ at f bigm
  linarith only [bigm,f]

#print axioms upperBound
end ArcCost.Endpoint.MD
end
