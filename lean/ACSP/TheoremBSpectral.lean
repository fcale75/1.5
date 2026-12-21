import ACSP.SplitSpectralEvaluation
import ACSP.PicardHamannLee

/-! # The split spectral diagram and degree one of Hamann–Lee -/
namespace ACSP.Picard
noncomputable section
variable (F : Type) [Field F] [NumberField F]

def SpectralDiagrams :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (t : ℕ) [Fact t.Prime], 3 < t → ℓ ≠ t →
    Sim.SplitSpectralDiagram t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ))

variable {F}

def SpectralDiagrams.laws (S : SpectralDiagrams F) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (t : ℕ) [Fact t.Prime] (ht : 3 < t) (ne : ℓ ≠ t),
    let P := S ℓ t ht ne
    P.torusAction ∧ P.pullback ∧ P.induction

def SpectralDiagrams.actions (S : SpectralDiagrams F) (a : S.laws) :
    GeometricActions F :=
  fun ℓ _ t _ ht ne => (S ℓ t ht ne).geometric (a ℓ t ht ne).1
    (a ℓ t ht ne).2.1 (a ℓ t ht ne).2.2

end
end ACSP.Picard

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


def spectralInputs (F : Type) [Field F] [NumberField F] [IsTotallyReal F] : Prop :=
  ∃ (S : Picard.SpectralDiagrams F) (a : S.laws),
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (Picard.ComplexGeometry.PrimeArtin ℓ)) ∧
    ∀ (σ : F →+* ℝ) (c : Fˣ) (b : F) [Fact (∀ r : F, r^2 ≠ b + 0*r)],
      Picard.ordinaryModels b σ c (S.actions a)

theorem spectralInputs.geometric (h : spectralInputs F) : geometricInputs F := by
  obtain ⟨S,a,art,models⟩ := h
  exact ⟨S.actions a,art,fun σ c b _ => (models σ c b).models⟩

include sig size in
theorem odd_spectral
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (model : AffineGroup.matrixModel R (definingAction H.left))
    (v : Balls.Place F) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (division : NoZeroDivisors (v.adicCompletion F ⊗[F] D))
    (central : arithmeticC F) (mp : allPlacesC F) (surface : spectralInputs F)
    (transfer : HilbertOddInputs (fix.ramified dim v odd division) law) :
    conclusion R :=
  odd_geometric H sig size fix dim real R model v odd division central mp surface.geometric transfer


theorem spectral (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : quaternionicModel σ R ∨ exceptionalModel σ R)
    (planes : arithmeticC F) (mpC : allPlacesC F) (surface : spectralInputs F)
    (odd : hilbertInputs F) (two : twoWD F) (central : rankTwoCentrality σ)
    (mp : allPlacesF4 σ) : conclusion R :=
  geometric R form planes mpC surface.geometric odd two central mp

end TheoremB
end
end ACSP.Arithmetic
