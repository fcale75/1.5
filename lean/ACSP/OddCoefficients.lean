import ACSP.OddCoefficientLevel
import ACSP.OddOrdinary

/-! # Theorem B at odd ramification from local functional equations

At the division prime one coefficient of the local representation suffices.
At split spherical primes we use one normalized principal series. -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D}

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries

open IntegralRows
open scoped Classical

open LocalGroups
local notation "box" => standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)
variable [IsTotallyReal F]

set_option maxHeartbeats 4700000 in
include dim in
theorem odd_coefficients
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (surface : Picard.OrdinarySurface B.a σ (Units.mk0 a sig.nonzero))
    {family : Set (HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (transfer : normalizedTransfer (r := r.divisionPlace) (Z₁)
      (coefficientCorrespondence (r := r.divisionPlace) (alg := r.completion.algebra)
        r.completion.model) family)
    (good : goodAttachment family ι) (localMatch : wildCompatibility family ι) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  have level := r.level_of_coefficients (PositiveNorms.model norms hd σ) hd transfer good localMatch
  have orderTwo : Affine.metaplectic (sig.diagonal m) B.a B.b :=
    (Affine.metaplectic_iff_order (I := Fin 3 ⊕ Fin m) (sig.diagonal m) B.a B.b).mpr mp
  have surf : Picard.HeckeIdealSurface B.a σ (Units.mk0 a sig.nonzero) :=
    Picard.OrdinarySurface.hecke (a := B.a) (σ := σ) (c := Units.mk0 a sig.nonzero) surface
  have sep := surf.separation sig.2.1 sig.other
  apply (Principal.model_order_two_iff _).mpr
  obtain ⟨e,attachment⟩ := RamifiedPrime.ComplexForms.tame r _
    (RamifiedPrime.LevelForms.complex r _ hd level)
  have inv := odd_separated_invariance sig dim hd r (from_affine B _ ambient |>.rank hd)
    (from_affine B _ plane |>.rank hd) sep e attachment (box).level (box).level_compact
  exact ((integral_of_rank_invariance sig hd inv).2
    (type_c_metaplectic _ σ hd (from_affine_meta B _ orderTwo))).1

end
end ACSP.Arithmetic
