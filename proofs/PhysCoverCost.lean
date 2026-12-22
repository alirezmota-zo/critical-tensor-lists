import PhysCoverStep
/-! Uniform price of the bent boxes. The excess quadratic score pays for
the nonconstant cubic coefficient, including when the speed is capped. -/
open Real Finset
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 2000000

variable {m K : ℕ} {Z c D ε J x t w : ℝ} {h : ℝ → ℝ}


def quartic (c D : ℝ) := 8*(qa c)^3 + 6*qa c*D
def rem4 (c D : ℝ) := 17^4*quartic c D
def marginConst (c D ε : ℝ) :=
  let B := 13*cubic c D/qa c
  B + 2*B^2/ε + ε/2

structure Fine (c D ε t : ℝ) : Prop where
  unit : t ≤ 1
  cubicSmall : 3*cubic c D*t ≤ c-qa c
  cubicTiny : 3*cubic c D*t ≤ 1/4
  fourth : rem4 c D*t ≤ qa c*ε/4
  margin : marginConst c D ε*t ≤ 1/2

namespace GridParams
variable (p : GridParams c D ε)
include p

lemma quartic_lo : 8*(qa c)^3 ≤ quartic c D :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) p.ha.le) p.hd.le)

lemma quartic_hi : 6*qa c*D ≤ quartic c D :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg p.ha.le _))

lemma rem4_pos : 0 < rem4 c D := by
  have h := p.ha
  have e := p.hd
  unfold rem4 quartic
  positivity

lemma margin_pos : 0 < marginConst c D ε := by
  have h := p.ha
  have e := p.he
  have k := p.hk
  unfold marginConst
  dsimp only
  positivity

lemma fine_width : ∃ w : ℝ, 0 < w ∧ ∀ t : ℝ, t ≤ w → Fine c D ε t := by
  have ha := p.ha
  have k := p.hk
  have t₁ := p.ca
  have t₂ := p.rem4_pos
  have t₃ := p.margin_pos
  have e := p.he
  have k' : 0 < 3*cubic c D := by positivity
  refine ⟨min 1 (min ((c-qa c)/(3*cubic c D))
    (min ((1/4)/(3*cubic c D)) (min ((qa c*ε/4)/rem4 c D) ((1/2)/marginConst c D ε)))),
    by positivity,?_⟩
  intro t ht
  simp only [le_min_iff] at ht
  exact ⟨ht.1,by rw [mul_comm]; exact (le_div_iff₀ k').mp ht.2.1,
    by rw [mul_comm]; exact (le_div_iff₀ k').mp ht.2.2.1,
    by rw [mul_comm]; exact (le_div_iff₀ t₂).mp ht.2.2.2.1,
    by rw [mul_comm]; exact (le_div_iff₀ t₃).mp ht.2.2.2.2⟩

lemma qa_third : 3*qa c ≤ c := by
  have u : 0 < 2*log 2 := mul_pos (by norm_num) (log_pos (by norm_num))
  have r : 2/3 ≤ 1/(2*log 2) := (le_div_iff₀ u).mpr (by linarith only [log_two_lt_d9])
  unfold qa
  linarith only [mul_le_mul_of_nonneg_left r p.hc.le]

private lemma surplus (a : GridTicket m c D ε J x) :
    (c-qa c)*(3*Wide.Q (slots a)+3*a.1.val+m-13*m-3)
     ≤ 3*(atom m a.1.val c (slots a) - (pace a)^2*m) := by
  have hcap : pace a ≤ sqrt (3*c) := min_le_left _ _
  have h0 : 0 ≤ pace a := le_min (sqrt_nonneg _) (sqrt_nonneg _)
  have cap := pow_le_pow_left₀ h0 hcap 2
  rw [sq_sqrt (mul_nonneg (by norm_num) p.hc.le)] at cap
  have h : (a.1.val:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast slots_upper a
  unfold atom
  linarith only [mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr p.qa_third),p.ha]

private lemma absorption (a : GridTicket m c D ε J x)
    (hm : 0 < m) (ht : 0 ≤ t) (small : Fine c D ε t) :
    -atom m a.1.val c (slots a)*t^2 +
      cubic c D*(3*Wide.Q (slots a)+3*a.1.val+m)*t^3 ≤
    -(pace a)^2*m*t^2 + 13*cubic c D*m*t^3 + t/4 := by
  let U := atom m a.1.val c (slots a) - (pace a)^2*m
  have hU : 0 ≤ U := sub_nonneg.mpr (p.speed_square hm a.1.val (slots a))
  have he := mul_le_mul_of_nonneg_right (p.surplus a)
    (show 0 ≤ cubic c D*t^3 from mul_nonneg p.hk.le (pow_nonneg ht _))
  have g := mul_le_mul_of_nonneg_right small.cubicSmall (mul_nonneg hU (sq_nonneg t))
  have h : 3*cubic c D*t^3 ≤ t/4 := by
    linarith only [mul_le_mul_of_nonneg_right small.cubicTiny (sq_nonneg t),
      mul_le_mul_of_nonneg_right small.unit ht]
  apply le_of_mul_le_mul_left _ p.ca
  unfold U at g
  linarith only [he,g,mul_le_mul_of_nonneg_left h p.ca.le]

omit p in
private lemma complete {A B y d : ℝ} (he : 0 < ε) (hA : 0 ≤ A) (hAB : A ≤ B) :
    A*(y^2-d^2) ≤ (B+2*B^2/ε)*(d-y)^2 + ε/2*d^2 := by
  have g : 2*A^2 ≤ 2*B^2/ε*ε := by
    rw [div_mul_cancel₀ _ he.ne']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hAB 2) (by norm_num)
  apply le_of_mul_le_mul_left _ he
  linarith only [mul_le_mul_of_nonneg_right g (sq_nonneg (d-y)),
    mul_le_mul_of_nonneg_right hAB (mul_nonneg he.le (sq_nonneg (d-y))),
    sq_nonneg (2*A*(y-d)-ε*d)]

private lemma cubic_payment {v : ℝ} (hv : sqrt (qa c) ≤ v)
    (ht : 0 ≤ t) (small : Fine c D ε t) (d : ℝ) :
    13*cubic c D*t^3+rem4 c D*t^4-payBack c D ε v*d^2*t ≤ (d-v*t)^2/2 := by
  have he := p.he
  have hp := p.hk
  have ha := p.ha
  have vp := (sqrt_pos_of_pos ha).trans_le hv
  let A := 13*cubic c D/v^2
  let B := 13*cubic c D/qa c
  have hv2 : qa c ≤ v^2 := (sq_sqrt ha.le).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) hv 2)
  have hAB : A ≤ B := div_le_div_of_nonneg_left (by positivity) ha hv2
  have hA : 0 ≤ A := by unfold A; positivity
  have h := complete (y:=v*t) (d:=d) he hA hAB
  have e : A*(v*t)^2=13*cubic c D*t^2 := by
    unfold A
    rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [mul_sub,e] at h
  have r : rem4 c D*t^3 ≤ ε/2*((d-v*t)^2+d^2) := by
    have v1 : rem4 c D*t ≤ v^2*ε/4 := by
      linarith only [small.fourth,mul_le_mul_of_nonneg_right hv2 he.le]
    linarith only [mul_le_mul_of_nonneg_right v1 (sq_nonneg t),
      mul_nonneg he.le (sq_nonneg (2*d-v*t))]
  have g : 13*cubic c D*t^2+rem4 c D*t^3-payBack c D ε v*d^2 ≤
      marginConst c D ε*(d-v*t)^2 := by
    change 13*cubic c D*t^2+rem4 c D*t^3-(A+ε)*d^2 ≤
      (B+2*B^2/ε+ε/2)*(d-v*t)^2
    linarith only [h,r]
  linarith only [mul_le_mul_of_nonneg_right g ht,
    mul_le_mul_of_nonneg_right small.margin (sq_nonneg (d-v*t))]

private lemma paid_margin (hm : room m c D ε x) {a : GridTicket m c D ε J x}
    (pass : paid a) (ht : 0 ≤ t) (small : Fine c D ε t) :
    ((m:ℝ)-a.1.val)*t - (pace a)^2*m*t^2 + 13*cubic c D*m*t^3 + t/4 +
      m*rem4 c D*t^4 + (t+m*(x/m-pace a*t)^2)/3 ≤ m*(x/m)^2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm.1
  let d := x/m
  have bound : (m:ℝ)+1-a.1.val ≤ 2*m*d*pace a-payBack c D ε (pace a)*m*d^2 := by
    refine le_trans pass (le_of_eq ?_)
    unfold quotaValue d
    field_simp
  have h := p.cubic_payment (show sqrt (qa c) ≤ pace a from
    p.speed_lower hm.1 _ _) ht small d
  change ((m:ℝ)-a.1.val)*t - (pace a)^2*m*t^2 + 13*cubic c D*m*t^3 + t/4 +
    m*rem4 c D*t^4 + (t+m*(d-pace a*t)^2)/3 ≤ m*d^2
  linarith only [ht,mul_le_mul_of_nonneg_right bound ht,mul_le_mul_of_nonneg_left h hm'.le,
    mul_nonneg hm'.le (sq_nonneg (d-pace a*t))]

def scaleBend (c D : ℝ) := bend (qa c) (cubic c D) (quartic c D)
def scaleLip (c D Z : ℝ) := bendLip (cubic c D) (quartic c D) Z

lemma bent_price (hm : room m c D ε x) {a : GridTicket m c D ε J x}
    (hh : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+D*s^3 ≤ h s)
    (pass : paid a) (ht : 0 ≤ t) (small : Fine c D ε t)
    (inside : ∀ i, scaleBend c D ((slots a i:ℝ)*t) ≤ Z) :
    ∑ i, (scaleBend c D (((slots a i:ℝ)+1)*t) +
       ((slots a i:ℝ)+1)*U6.radius m (pace a) (x/m) t -
       h (scaleBend c D ((slots a i:ℝ)*t))) ≤ (m:ℝ)*(x/m)^2 := by
  let ρ := U6.radius m (pace a) (x/m) t
  let u := slots a
  let n := a.1.val
  have hn : ∑ i, (u i:ℝ) = n := slots_sum a
  have rad : ((n:ℝ)+m)*ρ ≤ (t+m*(x/m-pace a*t)^2)/3 :=
    U6.radiusPrice hm.1 ht (slots_upper a)
  calc
    _ ≤ ∑ i, ((1-(u i:ℝ))*t - ((c-qa c)*(u i:ℝ)^2+2*qa c*u i+qa c)*t^2 +
        cubic c D*(3*(u i:ℝ)^2+3*u i+1)*t^3 + rem4 c D*t^4 + ((u i:ℝ)+1)*ρ) := by
      apply sum_le_sum
      intro i _
      rw [add_sub_right_comm]
      exact add_le_add (bend_distortion p.ha.le p.hk.le p.quartic_lo p.quartic_hi p.hc
        p.hd rfl hh (Nat.cast_nonneg (u i)) ht (inside i)) le_rfl
    _ = ((m:ℝ)-n)*t - atom m n c u*t^2 +
        cubic c D*(3*Wide.Q u+3*n+m)*t^3 + m*(rem4 c D*t^4) + ((n:ℝ)+m)*ρ := by
      simp only [atom,Wide.Q,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hn]
      ring
    _ ≤ _ := by
      have abs := p.absorption a hm.1 ht small
      have h := p.paid_margin hm pass ht small
      unfold n u at *
      linarith only [rad,abs,h]
/-- The wide-scale case reuses the very same ticket set on the original
coordinates. A large bent width forces the new width away from zero. -/
lemma large_width {z y : Vec m} {a b : GridTicket m c D ε J x} {w₀ : ℝ}
    (hm : room m c D ε x) (ap : paid a)
    (hy : ∀ i, 0 ≤ y i) (eq : ∀ i, scaleBend c D (y i) = z i)
    (hit : ∀ i, (slots a i:ℝ)*w ≤ y i)
    (hit' : ∀ i, z i ≤ ((slots b i:ℝ)+1)*t)
    (hw₀ : 0 < w₀) (hw : w₀ ≤ w) (ht : 0 ≤ t) : w₀/12 ≤ t := by
  have cmp : (a.1.val:ℝ)*w ≤ 2*(((b.1.val:ℝ)+m)*t) := by
    have point (i : Fin m) : (slots a i:ℝ)*w ≤ 2*(((slots b i:ℝ)+1)*t) := by
      have e : y i/2 ≤ z i := (bend_lower p.ha.le p.hk.le p.quartic_lo (hy i)).trans_eq
        (eq i)
      linarith only [hit i,e,hit' i]
    have g := sum_le_sum (s:=univ) (fun i _ => point i)
    simp only [← sum_mul,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,slots_sum] at g
    exact g
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm.1
  have ub : (b.1.val:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast slots_upper b
  have m0 : (0:ℝ) < m := by exact_mod_cast hm.1
  apply le_of_mul_le_mul_left _ m0
  linarith only [cmp,mul_le_mul (p.slots_lower hm ap) hw hw₀.le (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_right (show (b.1.val:ℝ)+m ≤ 3*m by linarith only [m1,ub]) ht]

lemma ordinary_price {w₀ σ : ℝ} (hm : room m c D ε x) {a : GridTicket m c D ε J x}
    (hh : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+D*s^3 ≤ h s)
    (pass : paid a) (hw₀ : 0 < w₀) (ht : w₀/24 ≤ t)
    (hsmall : 2*sqrt (3*c)*(x/m) ≤ c*(w₀/24)/4)
    (hs : 0 ≤ σ) (hs' : 12*σ ≤ c*(w₀/24)^2)
    (inside : ∀ i, (slots a i:ℝ)*t ≤ Z) :
    ∑ i, (((slots a i:ℝ)+1)*(t+σ) - h ((slots a i:ℝ)*t)) ≤ (m:ℝ)*(x/m)^2 := by
  let u := slots a
  let n := a.1.val
  have hm' : (0:ℝ) < m := by exact_mod_cast hm.1
  have hn : ∑ i, (u i:ℝ) = n := slots_sum a
  have t0 : 0 ≤ t := le_trans (by positivity) ht
  have hc := p.hc
  have q : (m:ℝ)/2 ≤ Wide.Q u := by
    refine (p.slots_lower hm pass).trans ?_
    change (n:ℝ) ≤ _
    rw [← hn]
    exact sum_le_sum fun i _ => by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (u i)
  have g : (m:ℝ)+1-n ≤ 2*x*sqrt (3*c) := le_trans pass (p.q_upper hm.2.1 _ _)
  have mn : (n:ℝ)+m ≤ 3*m := by
    have b : (n:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast slots_upper a
    have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm.1
    linarith only [b,m1]
  have defPrice : (m:ℝ)-n ≤ c*m*t/4 := by
    have j := mul_le_mul_of_nonneg_right hsmall hm'.le
    rw [mul_assoc,div_mul_cancel₀ _ hm'.ne'] at j
    linarith only [g,j,mul_le_mul_of_nonneg_left ht (mul_nonneg hc.le hm'.le)]
  have rad : ((n:ℝ)+m)*σ ≤ c*m*t^2/4 := by
    have j := hs'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ w₀/24) ht 2) hc.le)
    linarith only [mul_le_mul_of_nonneg_right mn hs,mul_le_mul_of_nonneg_left j hm'.le]
  calc
    _ ≤ ∑ i, (((u i:ℝ)+1)*(t+σ) - (2*((u i:ℝ)*t)+c*((u i:ℝ)*t)^2)) := by
      apply sum_le_sum
      intro i _
      have j : 0 ≤ (u i:ℝ)*t := by positivity
      exact sub_le_sub_left ((le_add_of_nonneg_right (mul_nonneg p.hd.le
        (pow_nonneg j 3))).trans (hh _ j (inside i))) _
    _ = ((n:ℝ)+m)*(t+σ) - (2*((n:ℝ)*t)+c*(Wide.Q u*t^2)) := by
      simp only [Wide.Q,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,mul_pow,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hn]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right defPrice t0,rad,
        mul_le_mul_of_nonneg_right q (show 0 ≤ c*t^2 by positivity),
        show 0 ≤ (m:ℝ)*(x/m)^2 by positivity]

end GridParams

end ArcCost.Endpoint.MD
end
