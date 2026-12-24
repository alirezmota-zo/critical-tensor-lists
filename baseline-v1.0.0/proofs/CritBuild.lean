import CritCross
/-! Physical v1 bent mesh restricted to the trimmed ticket list. -/
open Real Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000

variable {m K : ℕ} {Z c D ε J x t w : ℝ} {h : ℝ → ℝ}

open GridParams

namespace GridParams
variable (p : GridParams c D ε)
include p

lemma trimBuild {w₀ σ : ℝ} {C : ℕ} {T : Fin C → ℝ}
    (hz : 0 < Z) (hm : room m c D ε x)
    (hh : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+D*s^3 ≤ h s)
    (hw₀ : 0 < w₀) (fine : ∀ t, t ≤ w₀ → Fine c D ε t)
    (hsmall : 2*sqrt (3*c)*(x/m) ≤ c*(w₀/24)/4)
    (bk : Backup Z w₀ C σ T) (hs : 12*σ ≤ c*(w₀/24)^2)
    (hJ : stepPay c D + 1 ≤ J) (he : ε*(x^2/m) ≤ 1)
    (hJ' : netFactor Z c D*m/sqrt x+C ≤ J*m/sqrt x) :
    ∃ (L : Type) (_ : Fintype L), Nonempty (Cover m L Z ((x/m)^2) h) ∧
      (Fintype.card L:ℝ) ≤ tightCount m c D J x *
        (J*m/sqrt x) := by
  classical
  choose n bound nets using fun a : TightTicket m c D J x => p.net_exists hz hm (p.injectTicket hm a)
  unfold BentNet at nets
  choose R hR fit using nets
  let L := Σ a : TightTicket m c D J x, Fin (n a) ⊕ Fin C
  refine ⟨L,inferInstance,?_,?_⟩
  · let lo : L → Vec m
      | ⟨a,.inl j⟩ => fun i => scaleBend c D ((slots (p.injectTicket hm a) i:ℝ)*R a j)
      | ⟨a,.inr j⟩ => fun i => (slots (p.injectTicket hm a) i:ℝ)*T j
    let hi : L → Vec m
      | ⟨a,.inl j⟩ => fun i => scaleBend c D (((slots (p.injectTicket hm a) i:ℝ)+1)*R a j) +
          ((slots (p.injectTicket hm a) i:ℝ)+1)*U6.radius m (pace (p.injectTicket hm a)) (x/m) (R a j)
      | ⟨a,.inr j⟩ => fun i => ((slots (p.injectTicket hm a) i:ℝ)+1)*(T j+σ)
    have hzero : 0 ≤ h 0 := by simpa using hh 0 le_rfl hz.le
    refine U6.discard hzero lo hi ?_ ?_
    · rintro ⟨a,j|j⟩ i
      · have r := (hR a j).1
        have low : 0 ≤ (slots (p.injectTicket hm a) i:ℝ)*R a j := by positivity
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
      obtain ⟨a,w,pass,hw,hwZ,hit⟩ := p.trimCross hm hJ he (by positivity : 0 ≤ 2*Z) hy
      rcases le_total w w₀ with small|big
      · obtain ⟨j,hj,hj'⟩ := fit a w hw hwZ
        have r := (hR a j).1
        have low (i : Fin m) : scaleBend c D ((slots (p.injectTicket hm a) i:ℝ)*R a j) ≤ z i :=
          (p.map_mono (by positivity)
            ((mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)).trans (hit i).1)).trans_eq (eq i)
        refine ⟨⟨a,.inl j⟩,p.bent_price hm hh pass r (fine _ (hj.trans small))
          (fun i => (low i).trans (hzz i).2),fun i => ⟨low i,?_⟩⟩
        exact (eq i).symm.le.trans (p.map_high r (Nat.cast_nonneg (slots (p.injectTicket hm a) i))
          (hy i) (hit i).2 hj hj')
      · obtain ⟨b,v,bpass,hv,hvZ,bhit⟩ := p.trimCross hm hJ he hz.le hzz
        have wide := p.large_width hm pass (fun i => (hy i).1) eq
          (fun i => (hit i).1) (b:=p.injectTicket hm b) (fun i => (bhit i).2) hw₀ big hv
        obtain ⟨j,hj,hj'⟩ := bk.hit v hv hvZ
        have low (i : Fin m) : (slots (p.injectTicket hm b) i:ℝ)*T j ≤ z i :=
          (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)).trans (bhit i).1
        have lb : w₀/24 ≤ T j := by linarith only [wide,hj',bk.close]
        exact ⟨⟨b,.inr j⟩,p.ordinary_price hm hh bpass hw₀ lb hsmall bk.pos.le hs
          (fun i => (low i).trans (hzz i).2),
          fun i => ⟨low i,(bhit i).2.trans (mul_le_mul_of_nonneg_left hj' (by positivity))⟩⟩
  · have point (a : TightTicket m c D J x) : (n a:ℝ)+C ≤ J*m/sqrt x :=
      (add_le_add (bound a) le_rfl).trans hJ'
    calc
      (Fintype.card L:ℝ) = ∑ a : TightTicket m c D J x, ((n a:ℝ)+C) := by
        simp only [L,Fintype.card_sigma,Fintype.card_sum,Fintype.card_fin,Nat.cast_sum,Nat.cast_add]
      _ ≤ ∑ _ : TightTicket m c D J x, J*m/sqrt x := sum_le_sum (fun a _ => point a)
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,card_tightTickets]

end GridParams
end ArcCost.Endpoint.MD
end

