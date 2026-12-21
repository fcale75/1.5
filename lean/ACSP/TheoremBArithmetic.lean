import ACSP.RationalCentrality
import ACSP.TheoremBWeilDeligne

/-! # Theorem B with S-arithmetic centrality and the all-place restriction theorem -/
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

open scoped NumberField.AdeleRing
open Hermitian.ScalarPoints.Equations

def arithmeticC (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (d : I → Fˣ) (a b : F) (σ : F →+* ℝ),
    Affine.arithmeticCentrality d a b σ

def allPlacesC (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (d : I → Fˣ) (a b : F),
    2 ≤ Fintype.card I → ScalarPoints.AffineForm a b d → ScalarPoints.GeometricTypeC a b d →
    letI := TopologicalSpace.induced (entries (R := 𝔸ᶠ[F]) a b d) inferInstance
    letI : ∀ τ, TopologicalSpace (Affine.arch d a b τ) := Affine.realTopology d a b
    Nonempty (metaplecticKernel (Affine.allPlaces d a b) ≃+ RootDual F)

omit [IsTotallyReal F] in
theorem arithmeticC.central (h : arithmeticC F) : centralityC F :=
  fun d a b σ => Affine.arithmeticCentrality.central d a b (h d a b σ)

theorem allPlacesC.order (h : allPlacesC F) : metaplecticC F := by
  intro I _ _ d a b size aff typ
  obtain ⟨e⟩ := h d a b size aff typ
  exact (Nat.card_congr e.toEquiv).trans (real_root_dual F)

local notation "Q" => ScalarFixed.coordinates fix dim
local notation "law" => PositiveNorms.model (reduced_norm F) (fix.definite dim real) σ
set_option maxHeartbeats 7200000

include sig size in
theorem odd_arithmetic
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (model : AffineGroup.matrixModel R (definingAction H.left))
    (v : Balls.Place F) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (division : NoZeroDivisors (v.adicCompletion F ⊗[F] D))
    (central : arithmeticC F) (mp : allPlacesC F) (surface : surfaces F)
    (transfer : AlgebraicTransfer (fix.ramified dim v odd division) law) :
    conclusion R := by
  exact odd_algebraic H sig size fix dim real R model v odd division central.central mp.order
    surface transfer

theorem arithmetic (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (form : quaternionicModel σ R ∨ exceptionalModel σ R)
    (planes : arithmeticC F) (mpC : allPlacesC F) (surface : surfaces F)
    (odd : oddAlgebraic F) (two : twoWD F) (central : centralityF4 σ)
    (mp : metaplecticF4 σ) : conclusion R :=
  weil_deligne R form planes.central mpC.order surface odd two central mp

end TheoremB
end
end ACSP.Arithmetic
