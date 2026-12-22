import WideDefs

/-! A local exponential bound at an exact total for centered quadratic scores.
The proof uses finite moment identities and two unequal blocks. -/
open Real Finset Filter Topology
noncomputable section
namespace ArcCost.Endpoint.MD
set_option maxHeartbeats 1800000

private def valTilt (a b z : ℝ) := a*(z-1)+b*(3-z^2)
private def costTilt (a b : ℝ) := a^2 - 10*a*b + 33*b^2

private lemma costTilt_nonneg (a b : ℝ) : 0 ≤ costTilt a b := by
  unfold costTilt
  linarith only [sq_nonneg (a-5*b), sq_nonneg b]

private lemma scoreUpper {a b : ℝ} (hab : 0 < b ∨ (b = 0 ∧ a < 0)) :
    ∃ M : ℝ, 0 < M ∧ ∀ j : ℕ, valTilt a b j ≤ M := by
  rcases hab with hb | ⟨rfl, ha⟩
  · refine ⟨1+|a|+3*b+a^2/(4*b), by positivity, ?_⟩
    intro j
    have h : a*(j:ℝ) - b*j^2 ≤ a^2 / (4*b) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [sq_nonneg (a - 2*b*(j:ℝ))]
    unfold valTilt
    linarith only [h, neg_le_abs a]
  · refine ⟨1+|a|, by positivity, ?_⟩
    intro j
    unfold valTilt
    linarith only [mul_nonpos_of_nonpos_of_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) j), neg_le_abs a]

private lemma expBound {z η : ℝ} (hη : 0 ≤ η) (hz : z ≤ η) (hz' : z ≤ 1) :
    exp z ≤ 1+z+(1+η)*z^2/2 := by
  rcases le_total z 0 with h | h
  · have hp : 0 ≤ 1+z+z^2/2 := by nlinarith [sq_nonneg (1+z)]
    have he : exp z ≤ 1+z+z^2/2 := by
      rw [← neg_neg z, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), neg_neg]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (quadratic_le_exp_of_nonneg (neg_nonneg.mpr h)) hp)
      linarith only [show 0 ≤ z^4 by positivity]
    linarith only [he, mul_nonneg hη (sq_nonneg z)]
  · refine (exp_bound' h hz' zero_lt_three).trans ?_
    rw [show 3 = 1+1+1 from rfl]
    repeat rw [sum_range_succ]
    norm_num [Nat.factorial]
    linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg z), show 0 ≤ z^3 by positivity]

/- Residual of the geometric sum beyond a cutoff. The shifted score has
   mean M and centered coefficients a-2*b*z and b. -/
private def remainder (a b η t z : ℝ) : ℝ :=
  let M := a*z-b*(z^2+2*z)
  2*(1+t*M+(1+η)*t^2*(M^2/2 + costTilt (a-2*b*z) b))

private lemma remainder_nonneg (a b t z : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ remainder a b η t z := by
  let M := a*z-b*(z^2+2*z)
  have eq : remainder a b η t z = 1 + (1+t*M)^2 + η*(t*M)^2 +
      2*(1+η)*t^2*costTilt (a-2*b*z) b := by
    unfold remainder M
    ring
  rw [eq]
  have := costTilt_nonneg (a-2*b*z) b
  positivity

private lemma weightedSum (a b η t : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (1/2:ℝ)^j * (1+t*valTilt a b j+(1+η)*(t*valTilt a b j)^2/2) =
      2*(1+(1+η)*t^2*costTilt a b) - (1/2:ℝ)^n * remainder a b η t n := by
  induction n with
  | zero => simp [remainder]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, pow_succ (1/2:ℝ)]
    unfold remainder valTilt costTilt
    ring

private lemma oneTilt {a b η t M : ℝ} (hM : ∀ j : ℕ, valTilt a b j ≤ M)
    (hη : 0 ≤ η) (ht : 0 ≤ t) (htM : t*M ≤ η) (ht1 : t*M ≤ 1) (n : ℕ) :
    ∑ j ∈ range n, (1/2:ℝ)^j * exp (t*valTilt a b j) ≤
      2 * exp ((1+η)*t^2*costTilt a b) := by
  calc
    _ ≤ ∑ j ∈ range n, (1/2:ℝ)^j * (1+t*valTilt a b j+(1+η)*(t*valTilt a b j)^2/2) := by
      apply sum_le_sum
      intro j _
      have h := mul_le_mul_of_nonneg_left (hM j) ht
      exact mul_le_mul_of_nonneg_left (expBound hη (h.trans htM) (h.trans ht1)) (by positivity)
    _ ≤ 2*(1+(1+η)*t^2*costTilt a b) := by
      rw [weightedSum]
      exact sub_le_self _ (mul_nonneg (by positivity) (remainder_nonneg a b t n hη))
    _ ≤ _ := by
      rw [add_comm 1 ((1+η)*t^2*costTilt a b)]
      exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num)

private def mass {n K : ℕ} (g : Fin n → Fin (K+1)) : ℕ := ∑ i, (g i).val


private def blockScore {n K : ℕ} (a b : ℝ) (g : Fin n → Fin (K+1)) : ℝ :=
  ∑ i, valTilt a b (g i).val

private lemma blockMoment (n K : ℕ) {a b t c : ℝ}
    (hw' : ∀ N : ℕ, ∑ j ∈ range N, (1/2:ℝ)^j * exp (t*valTilt a b j) ≤ 2 * exp c) :
    ∑ g : Fin n → Fin (K+1), (1/2:ℝ)^(mass g) * exp (t*blockScore a b g) ≤
      2^n * exp (n*c) := by
  let w (_ : Fin n) (j : Fin (K+1)) :=
    (1/2:ℝ)^j.val * exp (t*valTilt a b j.val)
  have hw (i : Fin n) : ∑ j, w i j ≤ 2 * exp c := by
    unfold w
    rw [Fin.sum_univ_eq_sum_range (fun j => (1/2:ℝ)^j * exp (t*valTilt a b j))]
    exact hw' (K+1)
  calc
    _ = ∑ g : Fin n → Fin (K+1), ∏ i, w i (g i) := by
      apply sum_congr rfl
      intro g _
      unfold w mass blockScore
      rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← exp_sum, ← mul_sum]
    _ = ∏ i, ∑ j, w i j := (Fintype.prod_sum w).symm
    _ ≤ ∏ _ : Fin n, 2 * exp c := prod_le_prod₀
      (fun _ _ => sum_nonneg fun _ _ => by unfold w; positivity) (fun i _ => hw i)
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← exp_nat_mul]

/- The fiber injection is the one in WideTilt, reproduced here since that lemma is private. -/
private lemma fiberBound {m n b K : ℕ} (hb : 0 < b)
    (L : (Fin m → Fin (K+1)) → Fin n → Fin (K+1))
    (R : (Fin m → Fin (K+1)) → Fin b → Fin (K+1))
    (ht : ∀ f, mass f = mass (L f) + mass (R f))
    (hi : ∀ f g, L f = L g → R f = R g → f = g) (g : Fin n → Fin (K+1)) :
    (((comps m K).filter (fun f => L f = g)).card : ℝ) ≤
      2 * (2:ℝ)^(b+K) / sqrt b * (1/2)^mass g := by
  let T := (comps m K).filter (fun f => L f = g)
  change (T.card : ℝ) ≤ _
  by_cases hn : T.Nonempty
  · have hsum (f : ↥T) : mass g + mass (R f.val) = K := by
      obtain ⟨hc, hg⟩ := mem_filter.mp f.property
      rw [← hg, ← ht]
      exact (mem_filter.mp hc).2
    have hs (f : ↥T) : mass (R f.val) = K - mass g := by
      have := hsum f
      omega
    have hlt (f : ↥T) (i : Fin b) : (R f.val i).val < K - mass g + 1 := by
      have hj : (R f.val i).val ≤ mass (R f.val) :=
        single_le_sum (f := fun j => (R f.val j).val) (fun _ _ => Nat.zero_le _) (mem_univ i)
      exact Nat.lt_succ_of_le (hj.trans_eq (hs f))
    let enc : ↥T → ↥(comps b (K - mass g)) := fun f =>
      ⟨fun i => ⟨(R f.val i).val, hlt f i⟩, mem_filter.mpr ⟨mem_univ _, hs f⟩⟩
    have hinj : Function.Injective enc := by
      intro f h he
      apply Subtype.ext
      apply hi
      · exact (mem_filter.mp f.property).2.trans (mem_filter.mp h.property).2.symm
      · funext i
        have hv := congrArg Fin.val (congrFun (congrArg Subtype.val he) i)
        exact Fin.ext hv
    have hcard := Fintype.card_le_of_injective enc hinj
    rw [Fintype.card_coe, Fintype.card_coe] at hcard
    obtain ⟨f, hf⟩ := hn
    have hkm : K - mass g + mass g = K := by
      have := hsum ⟨f,hf⟩
      omega
    have hp : (2:ℝ)^(b+K) = 2^(b+(K-mass g)) * 2^mass g := by
      rw [← pow_add, add_assoc, hkm]
    calc
      _ ≤ ((comps b (K - mass g)).card : ℝ) := by exact_mod_cast hcard
      _ ≤ 2 * (2:ℝ)^(b+(K-mass g)) / sqrt b := sharpComps b _ hb
      _ = _ := by
        rw [hp, one_div, inv_pow]
        field_simp
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    positivity


private lemma conditioned {m n b K : ℕ} (hm : m = n+b) (hb : 0 < b)
    (L : (Fin m → Fin (K+1)) → Fin n → Fin (K+1))
    (R : (Fin m → Fin (K+1)) → Fin b → Fin (K+1))
    (ht : ∀ f, mass f = mass (L f) + mass (R f))
    (hi : ∀ f g, L f = L g → R f = R g → f = g)
    {α β t c : ℝ}
    (hw : ∀ N : ℕ, ∑ j ∈ range N, (1/2:ℝ)^j * exp (t*valTilt α β j) ≤ 2 * exp c) :
    (∑ f ∈ comps m K, exp (t*blockScore α β (L f))) ≤
      2 * (2:ℝ)^(m+K) / sqrt b * exp (n*c) := by
  calc
    _ = ∑ g : Fin n → Fin (K+1),
          ∑ f ∈ (comps m K).filter (fun f => L f = g), exp (t*blockScore α β (L f)) :=
      (sum_fiberwise (comps m K) L (fun f => exp (t*blockScore α β (L f)))).symm
    _ ≤ (2 * (2:ℝ)^(b+K) / sqrt b) *
        ∑ g : Fin n → Fin (K+1), (1/2:ℝ)^mass g * exp (t*blockScore α β g) := by
      rw [mul_sum]
      apply sum_le_sum
      intro g _
      calc
        _ = ∑ _f ∈ (comps m K).filter (fun f => L f = g), exp (t*blockScore α β g) := by
          apply sum_congr rfl
          intro f hf
          rw [(mem_filter.mp hf).2]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (fiberBound hb L R ht hi g) (exp_nonneg _)
    _ ≤ (2 * (2:ℝ)^(b+K) / sqrt b) * (2^n * exp (n*c)) :=
      mul_le_mul_of_nonneg_left (blockMoment n K hw) (by positivity)
    _ = 2 * (2:ℝ)^(m+K) / sqrt b * exp (n*c) := by
      rw [show m+K = b+K+n by omega, pow_add (2:ℝ) (b+K)]
      ring

private lemma splitExp (x y d : ℝ) {η : ℝ} (hη : 0 < η) (hd : 0 < d) :
    exp (d*(x+y)) ≤ exp (((1+η)*d)*x) + exp (((1+η)*d/η)*y) := by
  rcases le_total y (η*x) with h | h
  · refine le_trans (exp_le_exp.mpr ?_) (le_add_of_nonneg_right (exp_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left h hd.le]
  · refine le_trans (exp_le_exp.mpr ?_) (le_add_of_nonneg_left (exp_nonneg _))
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    linarith only [mul_le_mul_of_nonneg_left h hd.le]

private lemma smallLoss {v ε : ℝ} (hv : 0 ≤ v) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ (1+η)^3*v ≤ v+ε := by
  let η := min (1/2) (ε/(7*(v+1)))
  have hp : 0 < η := by unfold η; positivity
  have hu : η ≤ 1/2 := min_le_left _ _
  refine ⟨η, hp, hu, ?_⟩
  have he' : η*(7*(v+1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ht : (1+η)^3 ≤ 1+7*η := by
    have h2 : η^2 ≤ η := by nlinarith
    have h3 : η^3 ≤ η^2 := by nlinarith [mul_le_mul_of_nonneg_left h2 hp.le]
    linarith
  linarith only [hp, he', mul_le_mul_of_nonneg_right ht hv]

private lemma blockSizes {η : ℝ} (hp : 0 < η) (hu : η ≤ 1/2) :
    ∀ᶠ m : ℕ in atTop, ∃ n b : ℕ, m = n+b ∧ 0 < n ∧ 0 < b ∧
      (b:ℝ) ≤ m*η^2 ∧ m*η^2 ≤ 4*(b:ℝ) ∧ m*η^2 ≤ 4*(n:ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2/η^2))] with m hm
  have h2 : 2 ≤ (m:ℝ)*η^2 := (div_le_iff₀ (by positivity)).mp hm
  let b := ⌊(m:ℝ)*η^2⌋₊
  have hb : (b:ℝ) ≤ (m:ℝ)*η^2 := Nat.floor_le (by positivity)
  have hb' : (m:ℝ)*η^2 < b+1 := Nat.lt_floor_add_one _
  have hm' : (m:ℝ)*η^2 ≤ (m:ℝ)*(1/4) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hb0 : 0 < b := by exact_mod_cast (show (0:ℝ) < b by linarith)
  have hbm : b < m := by exact_mod_cast (show (b:ℝ) < m by linarith)
  refine ⟨m-b, b, by omega, by omega, hb0, hb, by linarith, ?_⟩
  rw [Nat.cast_sub hbm.le]
  linarith

private lemma fitBound {m n b : ℕ} (K : ℕ) {η v ε d t : ℝ}
    (hm : 0 < m) (hb : 0 < b) (hp : 0 < η)
    (hv : 0 ≤ v) (he : (1+η)^3*v ≤ v+ε)
    (hbsize : (m:ℝ)*η^2 ≤ 4*(b:ℝ)) (ht : (n:ℝ)*t^2 ≤ (m:ℝ)*((1+η)*d)^2) :
    2 * (2:ℝ)^(m+K) / sqrt b * exp (n*((1+η)*t^2*v)) ≤
      4/η * (2:ℝ)^(m+K) / sqrt m * exp ((v+ε)*m*d^2) := by
  have hs : sqrt m * η ≤ 2 * sqrt b := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    norm_num
    exact hbsize
  apply mul_le_mul _ (exp_le_exp.mpr ?_) (exp_nonneg _) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity), div_mul_eq_mul_div,
      div_mul_eq_mul_div, le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * (2:ℝ)^(m+K) by positivity)]
  · calc
      _ = (n*t^2)*((1+η)*v) := by ring
      _ ≤ (m*((1+η)*d)^2)*((1+η)*v) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = ((1+η)^3*v)*m*d^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)

private lemma scoreEq {m K : ℕ} (α β : ℝ) (f : Fin m → Fin (K+1)) (hf : f ∈ comps m K) :
    α*((K:ℝ)-m) + β*(3*m-Wide.Q (fun i => (f i).val)) = blockScore α β f := by
  have ht : ∑ i, ((f i).val:ℝ) = (K:ℝ) := by exact_mod_cast (mem_filter.mp hf).2
  unfold blockScore valTilt Wide.Q
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, ht, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- The smaller block has size near η² m. Pay the local atom factor on
    the complement of each tilted block, with the same variance bound. -/
theorem pointTilt {α β ε : ℝ} (h : 0 < β ∨ (β = 0 ∧ α < 0)) (he : 0 < ε) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ (K : ℕ) (d : ℝ), 0 < d → d ≤ t →
    (∑ f ∈ comps m K, exp (d * (α * ((K:ℝ)-m) + β * (3*m-Wide.Q (fun i => (f i).val))))) ≤
      C * (2:ℝ)^(m+K) / sqrt m * exp ((α^2-10*α*β+33*β^2+ε)*m*d^2) := by
  obtain ⟨M,hM,hu⟩ := scoreUpper h
  have hv := costTilt_nonneg α β
  obtain ⟨η,hp,hη,hc⟩ := smallLoss hv he
  refine ⟨η*η/((1+η)*M), 8/η, by positivity, by positivity, ?_⟩
  filter_upwards [blockSizes hp hη] with m hs
  intro K d hd hd'
  obtain ⟨n,b,rfl,hn,hb,hsb,hbsize,hnsize⟩ := hs
  have hm : 0 < n+b := by omega
  let t := (1+η)*d
  have ht : 0 < t := by unfold t; positivity
  have htM : t*M ≤ η*η := by
    unfold t
    linarith only [(le_div_iff₀ (by positivity : 0 < (1+η)*M)).mp hd']
  have hl : t*M ≤ η := htM.trans (by nlinarith)
  have hr : t/η*M ≤ η := by rwa [div_mul_eq_mul_div, div_le_iff₀ hp]
  have hln : (n:ℝ)*t^2 ≤ ((n+b:ℕ):ℝ)*((1+η)*d)^2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right n b) (by positivity)
  have hrb : (b:ℝ)*(t/η)^2 ≤ ((n+b:ℕ):ℝ)*((1+η)*d)^2 := by
    calc
      _ ≤ (((n+b:ℕ):ℝ)*η^2)*(t/η)^2 := mul_le_mul_of_nonneg_right hsb (sq_nonneg _)
      _ = _ := by unfold t; field_simp
  let L (f : Fin (n+b) → Fin (K+1)) (i : Fin n) := f (Fin.castAdd b i)
  let R (f : Fin (n+b) → Fin (K+1)) (i : Fin b) := f (Fin.natAdd n i)
  have htotal (f : Fin (n+b) → Fin (K+1)) : mass f = mass (L f) + mass (R f) :=
    Fin.sum_univ_add (fun i => (f i).val)
  have hi (f g : Fin (n+b) → Fin (K+1)) (hL : L f = L g) (hR : R f = R g) : f = g := by
    have ha (p : Fin (n+b) → Fin (K+1)) : Fin.append (L p) (R p) = p :=
      Fin.append_castAdd_natAdd
    exact (ha f).symm.trans ((congrArg₂ Fin.append hL hR).trans (ha g))
  have hq (f : Fin (n+b) → Fin (K+1)) :
      blockScore α β f = blockScore α β (L f) + blockScore α β (R f) :=
    Fin.sum_univ_add (fun i => valTilt α β (f i).val)
  have left := (conditioned rfl hb L R htotal hi
    (oneTilt hu hp.le ht.le hl (by linarith))).trans (fitBound K hm hb hp hv hc hbsize hln)
  have right := (conditioned (Nat.add_comm n b) hn R L
    (fun f => (htotal f).trans (Nat.add_comm _ _)) (fun f g r l => hi f g l r)
    (oneTilt hu hp.le (by positivity : 0 ≤ t/η) hr (by linarith))).trans
      (fitBound K hm hn hp hv hc hnsize hrb)
  calc
    _ ≤ ∑ f ∈ comps (n+b) K,
        (exp (t*blockScore α β (L f)) + exp (t/η*blockScore α β (R f))) := by
      apply sum_le_sum
      intro f hf
      rw [scoreEq α β f hf, hq f]
      exact splitExp _ _ d hp hd
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine (add_le_add left right).trans_eq ?_
      unfold costTilt
      ring

#print axioms pointTilt

end ArcCost.Endpoint.MD
end
