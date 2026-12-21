import ACSP.ToralReciprocityChoice
import ACSP.SupportScalars

/-! # The spectral hypothesis only on subrepresentations of principal series

For the normalized inducing character η it suffices that localization
at its toral parameter be nonzero. No parameter is requested for a
representation which does not embed into principal series.
-/
namespace ACSP.Picard.Sim
open LocalInertia ClassSet Weil
noncomputable section

structure InductionSupport (t : ℕ) [Fact t.Prime] (I k : Type) [Fintype I] [Field k] where
  Z : Type
  [ringZ : CommRing Z]
  [algZ : Algebra k Z]
  center : SmoothCenter (GroupAt ℚ_[t] I) k Z
  constants : ∀ {X : Type} [AddCommGroup X] [Module k X]
    (σ : GroupAt ℚ_[t] I →* X ≃ₗ[k] X) (sm : Smooth σ) (a : k) (x : X),
    center.act σ sm (algebraMap k Z a) x = a • x
  eval : (weil t →* GroupAt k I) → Z →ₐ[k] k
  convention : GroupAt k I →* GroupAt k I
  choice : convention = MonoidHom.id _ ∨ convention = dualGroup
  support : ∀ {X : Type} [AddCommGroup X] [Module k X] [Nontrivial X]
    (σ : GroupAt ℚ_[t] I →* X ≃ₗ[k] X) (sm : Smooth σ), Admissible σ →
    (∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) →
    ∀ (q : kˣ), q.val = (t : k) → ∀ η : Torus ℚ_[t] I →* kˣ, IsLocallyConstant η →
      Principal.Embeds (upper ℚ_[t] I) diag (halfModulus t I q * η) σ →
      inSupport (center.act σ sm) (eval (convention.comp (toralImage η)))

attribute [local instance] InductionSupport.ringZ InductionSupport.algZ
variable {I k : Type} [Fintype I] [Field k] {t : ℕ} [Fact t.Prime]
    (P : InductionSupport t I k)

def InductionSupport.value (φ : weil t →* GroupAt k I) : P.Z →+* k :=
  (P.eval (P.convention.comp φ)).toRingHom

theorem InductionSupport.principal [IsAlgClosed k] (q : kˣ) (hq : q.val = (t : k)) :
    P.center.PrincipalSeries (upper ℚ_[t] I) diag (K t I)
      (fun ξ => P.value (toralImage (normalized 1 (inverseHalf q) ξ))) := by
  intro X _ _ σ sm irr x A
  have ad := (Principal.embeds sm A).admissible (data t I 0).compact (data t I 0).iw
  have : Nontrivial X := by
    obtain ⟨g,_,ne⟩ := A.witness
    exact ⟨x,0,fun h => ne (congrFun ((congrArg A.f h).trans (map_zero _)) g)⟩
  have live := P.support σ sm ad irr q hq _ (normalized_smooth _ _ A.lc)
    (normalize_embedding sm A q)
  intro z v
  obtain ⟨a,e⟩ := A.scalar (data t I 0).compact (data t I 0).iw sm irr
    (P.center.act σ sm z) (P.center.commutes σ sm z)
  exact (e v).trans (congrArg (fun c : k => c • v)
    (scalar_of_support (P.center.act σ sm) _ (P.constants σ sm) live z a e))

def InductionSupport.spectral [IsAlgClosed k] (ne : (t : k) ≠ 0) : SpectralData t I k where
  Z := P.Z
  center := P.center
  eval := P.value
  μ := 1
  ν := inverseHalf (Units.mk0 _ ne)
  principal := P.principal _ rfl

theorem InductionSupport.change (η : Torus ℚ_[t] I →* kˣ) (gen : GenericRegular η)
    (wild : ∃ w ∈ weilWild t, torusParameter η w ≠ 1) :
    ∃ ξ : Torus ℚ_[t] I →* kˣ, GenericRegular ξ ∧
      (∃ w ∈ weilWild t, torusParameter ξ w ≠ 1) ∧ P.convention.comp (toralImage η) = toralImage ξ := by
  rcases P.choice with h|h
  · exact ⟨η,gen,wild,by rw [h]; rfl⟩
  exact ⟨η⁻¹,gen.inverse,wild_inverse wild,by rw [h,dual_toral]⟩

end
end ACSP.Picard.Sim
