import Arc
noncomputable section
open OAI.HyperbolicObstruction
namespace ArcCost
set_option maxHeartbeats 900000
def On (a b x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x ≤ a+b ∧ y ≤ a+b ∧ x^2+y^2=2*(a^2+b^2)

lemma endpoint {a b p q u v : ℝ} (hb : 0 ≤ b)
    (hg : (a+b)*v < (a-b)*u) (hv : 0 ≤ v)
    (ha : b ≤ a) (hp : p ≤ u+v) (d : p^2+q^2 ≤ 2*(u^2+v^2)) :
    a*p+b*q ≤ (a+b)*u+(a-b)*v := by
  have w : 0 < u-v := by
    by_contra! n
    linarith only [hg,mul_le_mul_of_nonneg_left (sub_nonpos.mp n)
      (sub_nonneg.mpr ha),mul_nonneg hb hv]
  have t : (u+v)*p+(u-v)*q ≤ 2*(u^2+v^2) := by
    linarith only [d,sq_nonneg (p-(u+v)),sq_nonneg (q-(u-v))]
  apply le_of_mul_le_mul_left _ w
  linarith only [mul_le_mul_of_nonneg_left t hb,
    mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hg.le)]

lemma sorted {a b p q u v : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : p ≤ u+v)
    (d : p^2+q^2 ≤ 2*(u^2+v^2)) :
    ∃ x y, On a b x y ∧ a*p+b*q ≤ x*u+y*v := by
  have A := hb.trans ha
  have E : On a b (a+b) (a-b) :=
    ⟨by positivity,sub_nonneg.mpr ha,le_rfl,by linarith,by ring⟩
  by_cases H : u^2+v^2 = 0
  · refine ⟨_,_,E,?_⟩
    have u0 : u = 0 := by nlinarith [sq_nonneg v]
    have v0 : v = 0 := by nlinarith [sq_nonneg u]
    have p0 : p = 0 := by nlinarith [sq_nonneg q]
    have q0 : q = 0 := by nlinarith [sq_nonneg p]
    simp [u0,v0,p0,q0]
  rcases lt_or_ge ((a+b)*v) ((a-b)*u) with c|c
  · exact ⟨_,_,E,endpoint hb c hv ha hp d⟩
  rcases lt_or_ge ((a+b)*u) ((a-b)*v) with e|e
  · refine ⟨a-b,a+b,⟨E.2.1,E.1,E.2.2.2.1,le_rfl,by ring⟩,?_⟩
    linarith only [endpoint hb e hu ha (by linarith only [hp] : p ≤ v+u)
      (by linarith only [d] : p^2+q^2 ≤ 2*(v^2+u^2))]
  let s := Real.sqrt (2*(a^2+b^2)/(u^2+v^2))
  have sn : 0 ≤ s := Real.sqrt_nonneg _
  have P : 0 < u^2+v^2 := lt_of_le_of_ne (by positivity) (Ne.symm H)
  have ss : s^2*(u^2+v^2) = 2*(a^2+b^2) :=
    (eq_div_iff P.ne').mp (Real.sq_sqrt (by positivity))
  have cap {U V : ℝ} (hU : 0 ≤ U)
      (m : (a-b)*U ≤ (a+b)*V) (f : U^2+V^2 = u^2+v^2) : s*U ≤ a+b := by
    have j := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr ha) hU) m 2
    have k : (s*U)^2 ≤ (a+b)^2 := by
      apply le_of_mul_le_mul_right _ P
      rw [mul_pow,mul_right_comm,ss,← f]
      linarith only [j]
    nlinarith only [k,show 0 ≤ a+b by positivity]
  refine ⟨s*u,s*v,⟨by positivity,by positivity,cap hu c rfl,cap hv e (add_comm _ _),
    by linarith only [ss]⟩,?_⟩
  have sq : (a*p+b*q)^2 ≤ ((s*u)*u+(s*v)*v)^2 := by
    linarith only [sq_nonneg (a*q-b*p),mul_le_mul_of_nonneg_left d
      (show 0 ≤ a^2+b^2 by positivity),congrArg (fun z : ℝ => z*(u^2+v^2)) ss]
  nlinarith only [sq,show 0 ≤ (s*u)*u+(s*v)*v by positivity]

theorem weighted {X : Type*} [MetricSpace X] (h : CATZero X) (A B C D : X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ x y, On a b x y ∧ a*dist A C + b*dist B D ≤
      x*((dist A B + dist C D)/2) + y*((dist B C + dist D A)/2) := by
  have d := disk h A B C D
  rcases le_total b a with g|g
  · apply sorted hb g (by positivity) (by positivity) _ d
    linarith only [dist_triangle A B C,dist_triangle C D A,dist_comm C A]
  · have t := sorted ha g (u:=(dist A B + dist C D)/2) (v:=(dist B C + dist D A)/2)
      (by positivity) (by positivity) (p:=dist B D) (q:=dist A C)
      (by linarith only [dist_triangle B C D,dist_triangle D A B,dist_comm D B])
      (by linarith only [d])
    obtain ⟨x,y,w,l⟩ := t
    rw [add_comm (a*_)]
    exact ⟨x,y,by simpa only [On,add_comm b a,add_comm (b^2) (a^2)] using w,l⟩
#print axioms weighted
end ArcCost
end
