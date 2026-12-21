import ACSP.PicardClassModels
import ACSP.TheoremBHilbert

/-! # Theorem B with levelwise Picard models of the Hodge class -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]


open Module

open LocalGroups FiniteIsometries RealIsometries QuadraticForms IntegralRows
open scoped TensorProduct Classical
variable [IsTotallyReal F]
    {W : Type} [AddCommGroup W] [Module Dᵐᵒᵖ W] {σ : F →+* ℝ}
    (H : RightForm D W) (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (dim : finrank F D = 4) (real : RealDivision F D)


open Principal
namespace TheoremB


open scoped Cayley.Octonion
set_option maxHeartbeats 7500000
local notation "law" => PositiveNorms.model (reduced_norm F) (fix.definite dim real) σ


def picardModels (F : Type) [Field F] [NumberField F] [IsTotallyReal F] : Prop :=
  ∃ spectral : Picard.PELRestriction F,
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (Picard.ComplexGeometry.PrimeArtin ℓ)) ∧
    ∀ (σ : F →+* ℝ) (c : Fˣ) (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)],
      Picard.classModels a σ c spectral.spectrum

theorem picardModels.surfaces (h : picardModels F) : surfaces F := by
  obtain ⟨spectral,art,models⟩ := h
  let u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Picard.ComplexGeometry.PrimeArtin ℓ :=
    fun ℓ _ => (art ℓ).some
  refine ⟨spectral,u,?_⟩
  intro σ c sign a _ ball
  exact ball.model_tower sign.1 sign.2 (models σ c a) u

include sig size in
theorem odd_picard_models
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (model : AffineGroup.matrixModel R (definingAction H.left))
    (v : Balls.Place F) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (division : NoZeroDivisors (v.adicCompletion F ⊗[F] D))
    (central : arithmeticC F) (mp : allPlacesC F) (surface : picardModels F)
    (transfer : HilbertOddInputs (fix.ramified dim v odd division) law) :
    conclusion R :=
  odd_hilbert H sig size fix dim real R model v odd division central mp surface.surfaces transfer


theorem picard_models (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : quaternionicModel σ R ∨ exceptionalModel σ R)
    (planes : arithmeticC F) (mpC : allPlacesC F) (surface : picardModels F)
    (odd : hilbertInputs F) (two : twoWD F) (central : rankTwoCentrality σ)
    (mp : allPlacesF4 σ) : conclusion R :=
  hilbert R form planes mpC surface.surfaces odd two central mp

end TheoremB
end
end ACSP.Arithmetic
