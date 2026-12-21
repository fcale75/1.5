import ACSP.TorsorSectionDescent
import ACSP.CechOddDescent

/-! # Translation invariants on an affine open of a finite torsor -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TensorProduct TopologicalSpace
noncomputable section
variable {X : Scheme.{0}} {M P : X.Modules} {G : Type}
    (pull : M ⟶ P) (act : G → (P ⟶ P))

structure TranslationChart (U : X.Opens) where
  S : Type
  [ringS : CommRing S]
  [alg : Algebra Γ(X,U) S]
  [flat : Module.FaithfullyFlat Γ(X,U) S]
  σ : G → S →ₗ[Γ(X,U)] S
  one : ∀ g, σ g 1 = 1
  graphs : S ⊗[Γ(X,U)] S ≃ₗ[Γ(X,U)] (G → S)
  formula : ∀ a b g, graphs (a ⊗ₜ[Γ(X,U)] b) g = a * σ g b
  sections : Γ(P,U) ≃ₗ[Γ(X,U)] (S ⊗[Γ(X,U)] Γ(M,U))
  base : ∀ x, sections (pull.app U x) = (1:S) ⊗ₜ[Γ(X,U)] x
  translates : ∀ g x, sections ((act g).app U x) = (σ g).rTensor Γ(M,U) (sections x)

attribute [local instance] TranslationChart.ringS TranslationChart.alg TranslationChart.flat
variable {pull act} {U : X.Opens} (T : TranslationChart pull act U)

include T in
theorem TranslationChart.injective : Function.Injective (pull.app U) := by
  intro x y eq
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := Γ(X,U)) (B := T.S)
  exact (T.base x).symm.trans ((congrArg T.sections eq).trans (T.base y))

include T in
theorem TranslationChart.lift [Fintype G] (x : Γ(P,U)) (fixed : ∀ g, (act g).app U x = x) :
    ∃ y, pull.app U y = x := by
  obtain ⟨y,e⟩ := torsor_descent T.σ T.graphs T.formula T.one (T.sections x)
    (fun g => (T.translates g x).symm.trans (congrArg T.sections (fixed g)))
  exact ⟨y,T.sections.injective ((T.base y).trans e)⟩

abbrev affineInside (U : X.Opens) := {V : X.Opens // V ≤ U ∧ IsAffineOpen V}

theorem inside_covers (U : X.Opens) : U ≤ ⨆ i : affineInside U, i.val := by
  intro x hx
  obtain ⟨_,⟨V,hV,rfl⟩,mem,le⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (U : Set X) from hx) U.isOpen
  exact Opens.mem_iSup.mpr ⟨⟨V,le,hV⟩,mem⟩

end
end ACSP.Inversion.ProjectivePair.Cech
