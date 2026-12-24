import Moving6
open ArcCost ArcCost.Endpoint Real Filter Topology
noncomputable section
namespace ArcCost.Endpoint.Physical
variable (p : Physical) {a b : ℕ}

theorem exactPower6 (H : p.Match a b) (hk : p.κ = 2) :
    Tendsto (fun m : ℕ => p.excess a b m (Fin (4^m))*((m:ℝ)/log m)^2)
      atTop (𝓝 (1/(16*3*p.c6*(log 2)^2))) := by
  have hd : Tendsto (fun m : ℕ => (log ((4^m:ℕ):ℝ)-m*log 4)/log m) atTop (𝓝 0) := by
    simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow,sub_self,zero_div]
    exact tendsto_const_nhds
  have e : (max 0 (1/2-0)/rate6 p.c6)^2 = 1/(16*3*p.c6*(log 2)^2) := by
    unfold rate6
    rw [div_pow,mul_pow,sq_sqrt (mul_nonneg (by norm_num) p.c6_pos.le)]
    have h := p.c6_pos
    have l := log_pos (show (1:ℝ)<2 by norm_num)
    norm_num
    field_simp
    ring
  rw [← e]
  exact p.polynomial6 H hk (L:=fun m => 4^m) (Eventually.of_forall fun _ => by positivity) hd

theorem implementation6 {U : Type} [Fintype U] [Nontrivial U] {m L : ℕ}
    (H : p.Match a b) (hm : 0 < m) (hl : 0 < L) (F : Type) [Field F]
    {A B C D : Fin m → U} (tree : SquareTree A B C D) :
    let E := p.excess a b m (Fin L)
    0 < E ∧ ∀ δ : ℝ, 0 ≤ δ →
      let M := (m:ℝ)*(p.C₀+δ)
      (Fixed A B C D (fun _ => a) (fun _ => b) F (fun _ => p.ξ) (fun _ => p.ζ) (Fin L) M ↔ E ≤ δ)
      ∧ (Flexible A B C D (fun _ => a) (fun _ => b) F (fun _ => p.ξ) (fun _ => p.ζ) (Fin L) M ↔ E ≤ δ) := by
  let _ : NeZero L := ⟨hl.ne'⟩
  exact ⟨p.positive H hm,fun _ hd => p.implementation H hm F tree hd⟩

#print axioms exactPower6
#print axioms implementation6
end ArcCost.Endpoint.Physical

namespace IndependentR4

theorem critical34 :
    Tendsto (fun m : ℕ => examplePrice.excess 3 4 m (Fin (4^m))*((m:ℝ)/log m)^2)
      atTop (𝓝 (49/(2400*(log 2)^2))) := by
  rw [← constant6_34]
  exact examplePrice.exactPower6 match34 price99.2

#print axioms critical34
end IndependentR4
end
