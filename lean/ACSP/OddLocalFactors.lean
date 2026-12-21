import ACSP.OneLevelTheoremB
import ACSP.LocalFactorGalois
import ACSP.SurfaceWithoutFiniteness

/-! # Theorem B at odd ramification with the local functional equation and geometric comparison -/
namespace ACSP.Arithmetic.RamifiedPrime
open NumberField Hermitian Hermitian.QuaternionModel FiniteQuaternions
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D}
    (r : RamifiedPrime B) (norm : B.NormTheorem)

local notation "J" => algebras B norm (ordinary B)

def LocalFactors : Prop :=
  ∃ e : PadicAlgCl 2 ≃+* ℂ, LocalGroups.LocalFactorGalois (r := r.divisionPlace)
    (alg := r.completion.algebra) r.completion.model (J).points e

theorem LocalFactors.level (h : r.LocalFactors norm) : r.LevelForms norm := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  obtain ⟨e,forms⟩ := h
  exact ⟨e,LocalGroups.LocalFactorGalois.oneLevel (r := r.divisionPlace)
    (alg := r.completion.algebra) r.completion.model r.completion.norm_eq forms⟩

end
end ACSP.Arithmetic.RamifiedPrime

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
open FiniteIsometries

open IntegralRows
open scoped Classical
local notation "C₀" => MonoidHom.ker (Principal.projection
  (IntegralRows.representation B (Fin 3 ⊕ Fin m) (sig.diagonal m)))

variable [IsTotallyReal F]


set_option maxHeartbeats 4200000 in
include dim in
theorem odd_local_factors
    (r : RamifiedPrime B)
    (ambient : TypeCCentrality B (sig.diagonal m) σ)
    (plane : TypeCCentrality B (sig.diagonal m ∘ Sum.inl) σ)
    (surface : Picard.SurfaceComparison B.a σ (Units.mk0 a sig.nonzero))
    (forms : r.LocalFactors (PositiveNorms.model norms hd σ))
    (mp : TypeCMetaplectic B (sig.diagonal m)) :
    Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  exact odd_one_level sig dim hd r ambient plane surface.fixed forms.level mp

end
end ACSP.Arithmetic
