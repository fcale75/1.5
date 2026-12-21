import ACSP.PicardGeometricInputs

/-! # Theorem B with a single spectral action on smooth geometric characters -/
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


def geometricInputs (F : Type) [Field F] [NumberField F] [IsTotallyReal F] : Prop :=
  ∃ spectral : Picard.GeometricActions F,
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (Picard.ComplexGeometry.PrimeArtin ℓ)) ∧
    ∀ (σ : F →+* ℝ) (c : Fˣ) (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)],
      Picard.geometricModels a σ c spectral

theorem geometricInputs.picard (h : geometricInputs F) : picardModels F := by
  obtain ⟨spectral,art,models⟩ := h
  exact ⟨spectral.restrictions,art,fun σ c a _ => (models σ c a).models⟩

include sig size in
theorem odd_geometric
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (model : AffineGroup.matrixModel R (definingAction H.left))
    (v : Balls.Place F) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (division : NoZeroDivisors (v.adicCompletion F ⊗[F] D))
    (central : arithmeticC F) (mp : allPlacesC F) (surface : geometricInputs F)
    (transfer : HilbertOddInputs (fix.ramified dim v odd division) law) :
    conclusion R :=
  odd_picard_models H sig size fix dim real R model v odd division central mp surface.picard transfer


theorem geometric (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : quaternionicModel σ R ∨ exceptionalModel σ R)
    (planes : arithmeticC F) (mpC : allPlacesC F) (surface : geometricInputs F)
    (odd : hilbertInputs F) (two : twoWD F) (central : rankTwoCentrality σ)
    (mp : allPlacesF4 σ) : conclusion R :=
  picard_models R form planes mpC surface.picard odd two central mp

end TheoremB
end
end ACSP.Arithmetic
