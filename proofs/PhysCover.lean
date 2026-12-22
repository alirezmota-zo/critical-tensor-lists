import PhysCoverMesh
/-! The complete upper covering construction. Each ticket has its own bent
mesh and a backup list of ordinary scales for large divisor widths. -/
open Real Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000

variable {m K : ℕ} {Z c D ε J x t w : ℝ} {h : ℝ → ℝ}

open GridParams

namespace GridParams
variable (p : GridParams c D ε)
include p

lemma build_cover {w₀ σ : ℝ} {C : ℕ} {T : Fin C → ℝ}
    (hz : 0 < Z) (hm : room m c D ε x)
    (hh : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+D*s^3 ≤ h s)
    (hw₀ : 0 < w₀) (fine : ∀ t, t ≤ w₀ → Fine c D ε t)
    (hsmall : 2*sqrt (3*c)*(x/m) ≤ c*(w₀/24)/4)
    (bk : Backup Z w₀ C σ T) (hs : 12*σ ≤ c*(w₀/24)^2)
    (hJ : stepPay c D ≤ J) (hJ' : netFactor Z c D+C ≤ J) :
    ∃ (L : Type) (_ : Fintype L), Nonempty (Cover m L Z ((x/m)^2) h) ∧
      (Fintype.card L:ℝ) ≤ (∑ K ∈ range (m+2), ((keep m K c D ε J x).card : ℝ)) *
        (J*m/sqrt x) := by
  classical
  choose n bound nets using fun a : GridTicket m c D ε J x => p.net_exists hz hm a
  unfold BentNet at nets
  choose R hR fit using nets
  let L := Σ a : GridTicket m c D ε J x, Fin (n a) ⊕ Fin C
  refine ⟨L,inferInstance,?_,?_⟩
  · let lo : L → Vec m
      | ⟨a,.inl j⟩ => fun i => scaleBend c D ((slots a i:ℝ)*R a j)
      | ⟨a,.inr j⟩ => fun i => (slots a i:ℝ)*T j
    let hi : L → Vec m
      | ⟨a,.inl j⟩ => fun i => scaleBend c D (((slots a i:ℝ)+1)*R a j) +
          ((slots a i:ℝ)+1)*U6.radius m (pace a) (x/m) (R a j)
      | ⟨a,.inr j⟩ => fun i => ((slots a i:ℝ)+1)*(T j+σ)
    have hzero : 0 ≤ h 0 := by simpa using hh 0 le_rfl hz.le
    refine U6.discard hzero lo hi ?_ ?_
    · rintro ⟨a,j|j⟩ i
      · have r := (hR a j).1
        have low : 0 ≤ (slots a i:ℝ)*R a j := by positivity
        exact ⟨p.map_nonneg low,(p.map_mono low
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) r)).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity)
            (U6.radius_nonneg _ _ _ r)))⟩
      · exact ⟨mul_nonneg (Nat.cast_nonneg _) (bk.nonneg j),
          mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right bk.pos.le)
            (bk.nonneg j) (by positivity)⟩
    · intro z hzz
      choose y hy eq using fun i => bend_inverse p.ha.le p.hk.le p.quartic_lo
        (hzz i).1 (hzz i).2
      obtain ⟨a,w,pass,hw,hwZ,hit⟩ := p.grid_cross hm hJ (by positivity : 0 ≤ 2*Z) hy
      rcases le_total w w₀ with small|big
      · obtain ⟨j,hj,hj'⟩ := fit a w hw hwZ
        have r := (hR a j).1
        have low (i : Fin m) : scaleBend c D ((slots a i:ℝ)*R a j) ≤ z i :=
          (p.map_mono (by positivity)
            ((mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)).trans (hit i).1)).trans_eq (eq i)
        refine ⟨⟨a,.inl j⟩,p.bent_price hm hh pass r (fine _ (hj.trans small))
          (fun i => (low i).trans (hzz i).2),fun i => ⟨low i,?_⟩⟩
        exact (eq i).symm.le.trans (p.map_high r (Nat.cast_nonneg (slots a i))
          (hy i) (hit i).2 hj hj')
      · obtain ⟨b,v,bpass,hv,hvZ,bhit⟩ := p.grid_cross hm hJ hz.le hzz
        have wide := p.large_width hm pass (fun i => (hy i).1) eq
          (fun i => (hit i).1) (b:=b) (fun i => (bhit i).2) hw₀ big hv
        obtain ⟨j,hj,hj'⟩ := bk.hit v hv hvZ
        have low (i : Fin m) : (slots b i:ℝ)*T j ≤ z i :=
          (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)).trans (bhit i).1
        have lb : w₀/24 ≤ T j := by linarith only [wide,hj',bk.close]
        exact ⟨⟨b,.inr j⟩,p.ordinary_price hm hh bpass hw₀ lb hsmall bk.pos.le hs
          (fun i => (low i).trans (hzz i).2),
          fun i => ⟨low i,(bhit i).2.trans (mul_le_mul_of_nonneg_left hj' (by positivity))⟩⟩
  · have hx := zero_lt_one.trans_le hm.2.1
    have hu : sqrt x ≤ m := by
      have g : (1:ℝ) ≤ m := by exact_mod_cast hm.1
      exact sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,hm.2.2.1.trans (by nlinarith only [g])⟩
    have cs : (C:ℝ) ≤ C*m/sqrt x := by
      rw [le_div_iff₀ (sqrt_pos_of_pos hx)]
      exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
    have point (a : GridTicket m c D ε J x) : (n a:ℝ)+C ≤ J*m/sqrt x := by
      refine (add_le_add (bound a) cs).trans ?_
      rw [← add_div,← add_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJ' (Nat.cast_nonneg _))
        (sqrt_nonneg _)
    calc
      (Fintype.card L:ℝ) = ∑ a : GridTicket m c D ε J x, ((n a:ℝ)+C) := by
        simp only [L,Fintype.card_sigma,Fintype.card_sum,Fintype.card_fin,Nat.cast_sum,Nat.cast_add]
      _ ≤ ∑ _ : GridTicket m c D ε J x, J*m/sqrt x := sum_le_sum (fun a _ => point a)
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,card_tickets]

end GridParams

/-- All scale and cardinality constants are chosen before the dimension
and before the moving parameter. Only positivity of D and of the residual
cubic coefficient is needed here. -/
theorem upperNet {Z c D : ℝ} {h : ℝ → ℝ}
    (hz : 0 < Z) (hc : 0 < c) (hd : 0 < D) (_hD : D ≤ c^2/2)
    (ha : 0 < qa c) (ha' : qa c < c/2) (hk : 0 < cubic c D)
    (hh : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+D*s^3 ≤ h s) : UpperNet Z c D h := by
  intro ε he
  have p : GridParams c D ε := ⟨hc,hd,ha,ha',hk,he⟩
  obtain ⟨w₀,hw₀,fine⟩ := p.fine_width
  obtain ⟨C,σ,T,bk,hs⟩ := backup_exists hz hc hw₀
  let J := max (stepPay c D) (netFactor Z c D+C)
  have jpos := p.stepPay_pos
  have pb := p.ceilPay_pos
  have hp : 0 < 2*sqrt (3*c) := by positivity
  let t := min 1 (min ((1/2)/(2*sqrt (3*c)))
    (min (sqrt (qa c)/ceilPay c D ε) ((c*(w₀/24)/4)/(2*sqrt (3*c)))))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,J,ht,jpos.trans_le (le_max_left _ _),?_⟩
  filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with m hm
  intro x hx hxt
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have key : x/m ≤ t := (div_le_iff₀ hm').mpr hxt
  unfold t at key
  simp only [le_min_iff] at key
  have hxm := (div_le_one hm').mp key.1
  have e := (le_div_iff₀ hp).mp key.2.1
  have lim : 2*x*sqrt (3*c) ≤ (m:ℝ)/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hm'] at e
    linarith only [e]
  have left : ceilPay c D ε*(x/m) ≤ sqrt (qa c) := by
    rw [mul_comm]
    exact (le_div_iff₀ pb).mp key.2.2.1
  have right : 2*sqrt (3*c)*(x/m) ≤ c*(w₀/24)/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp key.2.2.2
  exact p.build_cover hz ⟨hm,hx,hxm,lim,left⟩ hh hw₀ fine right bk hs
    (le_max_left _ _) (le_max_right _ _)

#print axioms upperNet
end ArcCost.Endpoint.MD
end
