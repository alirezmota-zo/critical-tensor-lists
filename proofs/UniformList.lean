import PhysMain
import AuditBridge

open Real Filter Topology ArcCost ArcCost.Endpoint ArcCost.Endpoint.MD
noncomputable section
namespace CriticalLists
set_option maxHeartbeats 2000000

private lemma late (f : ℕ → ℕ) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ i, f i = m → k ≤ i := by
  filter_upwards [eventually_gt_atTop ((Finset.range k).sup f)] with m hm i he
  by_contra! h
  have hl : f i ≤ (Finset.range k).sup f := Finset.le_sup (Finset.mem_range.mpr h)
  exact hm.not_ge (he ▸ hl)

/-- Turn a sequential limit into a uniform tail estimate. -/
theorem tail {F : ℕ → ℝ → ℝ} {A ε : ℝ}
    (law : ∀ X : ℕ → ℝ, Regime X → Tendsto (fun m => F m (X m)) atTop (𝓝 A))
    (he : 0 < ε) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m → ∀ x : ℝ, 1 ≤ x →
      x / m ≤ 1 / ((K:ℝ)+1) → (K:ℝ) ≤ x^2/m → |F m x - A| ≤ ε := by
  classical
  by_contra! neg
  choose f hf x hx hu hl fail using neg
  obtain ⟨_,hgg,ht,hr,_⟩ := budgetData (show (0:ℝ) < 1 by norm_num)
  let Y := loss6 (budget 1)
  have g : Regime Y := regimeOfCrossover hgg ht hr
  let X (m : ℕ) := if h : ∃ i, f i = m then x h.choose else Y m
  have transfer (P : ℕ → ℝ → Prop) (good : ∀ᶠ m in atTop, P m (Y m))
      (main : ∀ᶠ i in atTop, P (f i) (x i)) : ∀ᶠ m in atTop, P m (X m) := by
    obtain ⟨k,hk⟩ := eventually_atTop.1 main
    filter_upwards [good,late f k] with m hm h
    unfold X
    split
    · next h' =>
        have p := hk h'.choose (h _ h'.choose_spec)
        rw [h'.choose_spec] at p
        exact p
    · exact hm
  have gx : Regime X := by
    constructor
    · exact transfer (fun _ z => 1 ≤ z) g.positive (Eventually.of_forall hx)
    · apply tendsto_order.2
      constructor
      · intro a ha
        apply transfer (fun m z => a < z/m) (g.small.eventually_const_lt ha)
        filter_upwards with i
        exact ha.trans_le (div_nonneg (zero_le_one.trans (hx i)) (Nat.cast_nonneg _))
      · intro b hb
        apply transfer (fun m z => z/m < b) (g.small.eventually_lt_const hb)
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/b))]
          with i hi
        have h : 1/b < (i:ℝ)+1 := by linarith
        exact (hu i).trans_lt ((div_lt_iff₀ (by positivity : (0:ℝ) < (i:ℝ)+1)).mpr
          (by linarith only [(div_lt_iff₀ hb).mp h]))
    · apply tendsto_atTop.2
      intro a
      apply transfer (fun m z => a ≤ z^2/m) (g.large.eventually (eventually_ge_atTop a))
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)] with i hi
      exact hi.trans (hl i)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp (law X gx) ε he)
  have h := hk (f k) (hf k)
  have hfk : ∃ i, f i = f k := ⟨k,rfl⟩
  dsimp only [X] at h
  rw [Real.dist_eq,dite_eq_left hfk] at h
  have bad := fail hfk.choose
  rw [hfk.choose_spec] at bad
  exact bad.not_ge h.le

/-- One estimate from the bounded window to all moderate deviations. -/
theorem uniform {Z c D ε : ℝ} {h : ℝ → ℝ}
    (hc : 0 < c) (hd : 0 < D) (hD : D ≤ c^2/2)
    (lower : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2+D*s^3 ≤ h s)
    (upper : ∀ d : ℝ, D < d → ∃ z : ℝ, 0 < z ∧ z ≤ Z ∧
      ∀ s ∈ Set.Icc 0 z, h s ≤ 2*s+c*s^2+d*s^3) (he : 0 < ε) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x ≤ t*m →
      |Wide.err Z h c m x - coeff c D*(x^2/m)| ≤ C + ε*(x^2/m) := by
  obtain ⟨z,hz,hzZ,hz'⟩ := upper (D+1) (by linarith)
  have lo : ∀ s : ℝ, 0 ≤ s → s ≤ Z → 2*s+c*s^2 ≤ h s := fun s hs h =>
    (le_add_of_nonneg_right (by positivity)).trans (lower s hs h)
  obtain ⟨a,R,ha,hR,hw⟩ := Wide.window hc (show 0 < D+1 by positivity) hz hzZ lo hz'
  obtain ⟨K,hK⟩ := tail (F:=dev Z h c) (MD.law hc hd hD lower upper) he
  let C := R*(1+(K:ℝ))+|coeff c D| * K
  have hC : 0 < C := by unfold C; positivity
  refine ⟨min a (1/((K:ℝ)+1)),C,lt_min ha (by positivity),hC,?_⟩
  filter_upwards [hw,eventually_ge_atTop K,eventually_gt_atTop 0] with m hb hm mp
  intro x hx hx'
  have hm' : (0:ℝ) < m := by positivity
  have hp := zero_lt_one.trans_le hx
  let Y := x^2/(m:ℝ)
  have hy : 0 < Y := by unfold Y; positivity
  have hh := (div_le_iff₀ hm').2 hx'
  rcases le_total (K:ℝ) Y with hk|hk
  · have htail := hK m hm x hx (le_min_iff.1 hh).2 hk
    have eq : Wide.err Z h c m x - coeff c D*Y =
        (dev Z h c m x - coeff c D)*Y := by
      rw [sub_mul,dev,div_mul_cancel₀ _ hy.ne']
    rw [eq,abs_mul,abs_of_pos hy]
    exact (mul_le_mul_of_nonneg_right htail hy.le).trans (le_add_of_nonneg_left hC.le)
  · have h0 := hb x hx ((div_le_iff₀ hm').1 (le_min_iff.1 hh).1)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos hy]
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg he.le hy.le))
    exact add_le_add (h0.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hk) hR.le))
      (mul_le_mul_of_nonneg_left hk (abs_nonneg _))

theorem tensor (p : Physical) {a b : ℕ} (H : p.Match a b) (hk : p.κ = 2)
    {ε : ℝ} (he : 0 < ε) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x ≤ t*m →
      ∀ (F : Type) [Field F] (U : Type) [Fintype U] [Nontrivial U]
        (A B C' D : Fin m → U), SquareTree A B C' D →
      let S := p.tensorSizes F A B C' D a b ((x/m)^2)
      S = R6Audit.boundedSizes p.Z p.h m ((x/m)^2) ∧
      IsLeast S (sInf S) ∧ 0 < sInf S ∧
      |log (↑(sInf S) : ℝ) - center6 m + (1/2)*log x + rate6 p.c6*x -
        coeff p.c6 (physicalD p)*(x^2/m)| ≤ C + ε*(x^2/m) := by
  obtain ⟨hd,hD,lo,hi⟩ := arcData p hk
  obtain ⟨t,C,ht,hC,u⟩ := uniform p.c6_pos hd hD.le lo hi he
  refine ⟨t,C,ht,hC,?_⟩
  filter_upwards [u,eventually_gt_atTop 0] with m hm mp
  intro x hx hx' F _ U _ _ A B C' D tree
  dsimp only
  rw [p.tensorSizes_eq F H mp tree (sq_nonneg _),R6Audit.clipSizes p.Z_pos.le]
  have xp := zero_lt_one.trans_le hx
  have mi := Nat.sInf_mem (min6 mp (p.curve6 hk) (show 0 < (x/m)^2 by positivity))
  refine ⟨rfl,⟨mi,fun _ h => Nat.sInf_le h⟩,?_,hm x hx hx'⟩
  obtain ⟨L,i,⟨cov⟩,eq⟩ := mi
  obtain ⟨l,_⟩ := cov.covers (fun _ => 0) (fun _ => ⟨le_rfl,p.Z_pos.le⟩)
  have : Nonempty L := ⟨l⟩
  rw [eq]
  exact Fintype.card_pos

#print axioms uniform
#print axioms tensor
end CriticalLists
end

