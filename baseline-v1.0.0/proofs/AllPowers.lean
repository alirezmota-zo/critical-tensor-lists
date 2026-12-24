import Select
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open Finset
noncomputable section
namespace ArcCost
set_option maxHeartbeats 1600000
variable {U F I J L : Type} [Fintype U] [Nontrivial U] [Field F] [Fintype I] [Fintype J] [Fintype L]

theorem dominate [Nonempty J] (x : NP U F) (y : J → NP U F)
    (h : ∀ f : Spec F U, ∃ j, f.val (cl x) ≤ f.val (cl (y j))) (s : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      cl x ^ (s*n) ≤ (c:TC U F)*((2 * ∑ j, cl (y j) ^ s)^n) := by
  have gap (f : Spec F U) :
      f.val (cl x ^s) < f.val (2 * ∑ j, cl (y j) ^ s) := by
    obtain ⟨j,hj⟩ := h f
    let φ := normalizedSpectrum.toRingHom f
    change φ (cl x ^s) < φ (2 * ∑ j, cl (y j) ^ s)
    rw [map_pow,map_mul,map_ofNat,map_sum]
    have a : φ (cl x) ^ s ≤ φ (cl (y j) ^ s) := by
      rw [map_pow]; exact pow_le_pow_left' hj s
    have b : 0 < φ (cl (y j)^s) := by
      rw [map_pow]
      exact pow_pos (spectral_value_pos f (y j).toMul.property) _
    have u := Finset.single_le_sum (f:=fun i => φ (cl (y i)^s)) (fun _ _ => bot_le) (mem_univ j)
    rw [two_mul]
    exact a.trans_lt (lt_add_of_pos_right _ b |>.trans_le (add_le_add u u))
  have nz : (2*∑ j, cl (y j)^s : TC U F) ≠ 0 := by
    intro e
    obtain ⟨f,hf⟩ := spectrum_nonempty.{0} U F
    have v := gap ⟨f,hf⟩
    rw [e] at v
    change _ < normalizedSpectrum.toRingHom ⟨f,hf⟩ 0 at v
    rw [map_zero] at v
    exact (not_lt_of_ge bot_le) v
  obtain ⟨c,hc,b⟩ := strictSpectralComparison U F _ _ (pow_ne_zero s x.toMul.property) nz gap
  refine ⟨c,hc,fun n hn => ?_⟩
  rw [pow_mul,← nsmul_eq_mul]
  exact b n hn

omit [Nontrivial U] in
lemma tally {n : ℕ} (f : Fin n → J) :
    ∃ w : J → ℕ, (∑ j, w j=n) ∧
    ∀ {T : Type 1} [CommMonoid T] (y : J → T), ∏ i, y (f i) = ∏ j, y j ^ w j := by
  classical
  let fiber (j) := univ.filter (fun i => f i=j)
  refine ⟨fun j => (fiber j).card,?_,?_⟩
  · simpa [fiber] using Finset.sum_fiberwise' (s := Finset.univ) f (fun _ => (1:ℕ))
  · intro T _ y
    simpa [fiber] using (Finset.prod_fiberwise' (s := Finset.univ) f y).symm

lemma payWords (x : NP U F) (y : J → NP U F) (z : L → TC U F)
    (n c s : ℕ)
    (h : cl x ^ (s*n) ≤ (c:TC U F)*((2 * ∑ j, cl (y j)^s)^n))
    (bounds : ∀ w : J → ℕ, ∑ j, w j=s*n → ∃ l, ∏ j, cl (y j)^w j ≤ z l) :
    cl x ^ (s*n) ≤ ∑ l, (2:TC U F)^(c+(1+Fintype.card J)*n)*z l := by
  have wr (f : Fin n → J) : ∏ i, (cl (y (f i))^s) ≤ ∑ l, z l := by
    obtain ⟨w,hw,eq⟩ := tally f
    obtain ⟨l,hl⟩ := bounds (fun j => s*w j) (by rw [← Finset.mul_sum,hw])
    rw [eq (fun j => cl (y j)^s)]
    simp only [← pow_mul]
    exact hl.trans (any_term z l)
  have exp : (∑ j, cl (y j)^s)^n ≤
      ((Fintype.card J : TC U F)^n) * ∑ l, z l := by
    have d : (∑ j, cl (y j)^s)^n =
        ∑ f : Fin n → J, ∏ i, cl (y (f i))^s := by
      simpa using Fintype.prod_sum (fun (_ : Fin n) j => cl (y j)^s)
    rw [d]
    apply (tsum wr).trans_eq
    simp
  have e : (c:TC U F) * (2:TC U F)^n * (Fintype.card J : TC U F)^n ≤
      (2:TC U F)^(c+(1+Fintype.card J)*n) := by
    have v : c*2^n*(Fintype.card J)^n ≤ 2^(c+(1+Fintype.card J)*n) := by
      rw [Nat.add_mul,one_mul,pow_add,pow_add,pow_mul,← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=c)).le)
        (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=Fintype.card J)).le _)
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (scalar (U:=U) (F:=F) v)
  apply h.trans
  rw [mul_pow,← mul_assoc,← Finset.mul_sum]
  refine (mul_mono (le_refl _) exp).trans ?_
  rw [← mul_assoc]
  exact mul_mono e (le_refl _)
#print axioms dominate
#print axioms payWords
end ArcCost
end
