import ACSP.ProjectionIntegral

/-! # The Gelfand trick for a character -/
namespace ACSP.Gelfand
open Frequency Wild
noncomputable section
variable {K : Type} [Group K] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {ρ : K →* Y ≃ₗ[ℂ] Y} {χ : K →* ℂˣ}
variable {G : Type} [Group G] {i : K →* G} {τ : G →* Y ≃ₗ[ℂ] Y}

structure Reversal [TopologicalSpace K] (i : K →* G) (χ : K →* ℂˣ) where
  flip : G → G
  rev : ∀ a b, flip (a*b) = flip b * flip a
  j : K → K
  ct : Continuous j
  inv : Function.Involutive j
  anti : ∀ a b, j (a*b) = j b * j a
  rest : ∀ a, flip (i a) = i (j a)
  fix : ∀ a, χ (j a) = χ a
  test : ∀ g, (∀ a b, i a * g = g * i b → χ a = χ b) →
    ∃ a b, flip g = i a * g * i b ∧ χ a * χ b = 1

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [TotallyDisconnectedSpace K]

omit [IsTopologicalGroup K] [CompactSpace K] [TotallyDisconnectedSpace K] in
theorem Reversal.symmetric (R : Reversal i χ) (f : G → ℂ)
    (left : ∀ a g, f (i a*g) = (χ a : ℂ) * f g)
    (right : ∀ g a, f (g*i a) = (χ a : ℂ) * f g) (g : G) : f g = f (R.flip g) := by
  by_cases h : ∀ a b, i a * g = g * i b → χ a = χ b
  · obtain ⟨a,b,e,hb⟩ := R.test g h
    rw [e,right,left,← mul_assoc,mul_comm (χ b : ℂ),← Units.val_mul,hb,Units.val_one,one_mul]
  push Not at h
  obtain ⟨a,b,e,ne⟩ := h
  have t := congrArg f e
  rw [left,right] at t
  have u := congrArg (fun z => f (R.flip z)) e
  rw [R.rev,R.rev,R.rest,R.rest,right,left,R.fix,R.fix] at u
  have vanish (z : ℂ) (hz : (χ a : ℂ) * z = (χ b : ℂ) * z) : z = 0 :=
    Classical.byContradiction fun nz => ne (Units.ext (mul_right_cancel₀ nz hz))
  exact (vanish _ t).trans (vanish _ u).symm

theorem Projection.commute (P : Projection (τ.comp i) χ)
    (sm : ∀ x, IsLocallyConstant (fun g => τ (i g) x))
    (lc : IsLocallyConstant χ) (R : Reversal i χ)
    (x : Y) (hx : Eigen (τ.comp i) χ x) (g h : G) :
    P.op (τ g (P.op (τ h x))) = P.op (τ h (P.op (τ g x))) := by
  obtain ⟨A⟩ := exists_average (N := K) (k := ℂ) orders
  have symm (z : Y) (hz : Eigen (τ.comp i) χ z) (u : G) :
      P.op (τ u z) = P.op (τ (R.flip u) z) := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro L
    rw [map_sub,sub_eq_zero]
    apply R.symmetric (fun v => L (P.op (τ v z))) _ _ u
    · intro a t
      simp only [map_mul,LinearEquiv.mul_apply,show P.op (τ (i a) (τ t z)) =
        (χ a : ℂ) • P.op (τ t z) from P.equiv sm lc a _,map_smul,smul_eq_mul]
    intro t a
    simp only [map_mul,LinearEquiv.mul_apply,show τ (i a) z = (χ a : ℂ) • z from hz a,
      map_smul,smul_eq_mul]
  rw [symm x hx g,symm _ (P.eig _) h]
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  let T (v : G) := (L.comp P.op).comp (τ v).toLinearMap
  rw [map_sub,sub_eq_zero]
  change T g (P.op (τ h x)) = T (R.flip h) (P.op (τ (R.flip g) x))
  rw [← P.moment sm lc A,← P.reversed sm lc A R.j R.ct R.anti R.inv]
  apply congrArg A.integral
  funext a
  have e := symm x hx (g * i a * h)
  simp only [R.rev,R.rest,map_mul] at e
  simp only [LinearEquiv.mul_apply] at e
  simp only [T,LinearMap.comp_apply,LinearEquiv.coe_coe,twist,R.fix,
    MonoidHom.comp_apply,map_smul,e]

end
end ACSP.Gelfand
