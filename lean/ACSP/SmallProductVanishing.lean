import ACSP.HamannLeeDegreeOne

/-! # Passing from sufficiently small product levels to a bound away from p

At infinite p-level the module in the first assertion of Theorem 5.3
does not depend on the initial subgroup at p. A single open subgroup
of the entire adelic group is allowed to bound the product level. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {H R I k : Type} [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R] [Fintype I] [Field k]
    {ℓ t : ℕ} [Fact ℓ.Prime] [Fact t.Prime] [Algebra (ZMod ℓ) k]
    {A : PrimeCohomology H ℓ} {e : H ≃ₜ* R × GroupAt ℚ_[t] I}
    {P : GeometricSpectralAction t I k}

def PrimeCohomology.smallProducts (A : PrimeCohomology H ℓ)
    (e : H ≃ₜ* R × GroupAt ℚ_[t] I) (P : GeometricSpectralAction t I k) : Prop :=
  ∃ N : OpenSubgroup H, ∀ (U : OpenSubgroup R) (cp : IsCompact (U : Set R))
    (K : LocalLevel t I), (levelAt e U cp K).group ≤ N.toSubgroup →
      ((A.localTower e U cp).extend k).ramifiedVanishing P

theorem PrimeCohomology.smallProducts.away [Infinite k] [Algebra.IsAlgebraic (ZMod ℓ) k]
    (h : A.smallProducts e P) : A.geometricVanishing e P := by
  obtain ⟨N,v⟩ := h
  let M := OpenSubgroup.comap e.symm.toMulEquiv.toMonoidHom e.symm.continuous N
  obtain ⟨W,deep⟩ := product_refinement M
  obtain ⟨q,hq⟩ := deep.exists
  refine ⟨W,?_⟩
  intro U le cp
  apply LocalTower.ramifiedVanishing.zero P (ZMod ℓ)
  apply v U cp (LocalLevel.principal t I q)
  intro x hx
  have y : e x ∈ W.toSubgroup.prod (fullLevel t I q) := ⟨le hx.1,hx.2⟩
  have z : e.symm (e x) ∈ N := hq y
  rwa [e.symm_apply_apply] at z

end
end ACSP.Picard.Sim.Ball.DoubleCosets
