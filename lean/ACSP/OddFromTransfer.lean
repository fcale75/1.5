import ACSP.QuaternionicHeckeTransfer
import ACSP.OddFromSupport

/-! # Theorem B at an odd ramified prime via complex Hecke transfer -/
namespace ACSP.Arithmetic.RamifiedPrime
open NumberField Hermitian Hermitian.QuaternionModel FiniteQuaternions
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D}
    (r : RamifiedPrime B) (norm : B.NormTheorem)

local notation "J" => algebras B norm (ordinary B)


open LocalGroups

theorem level_of_transfer {S : Set (HeckeDataAt r.v)} {e : PadicAlgCl 2 ≃+* ℂ}
    (transfer : transferAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model (J).points S)
    (good : goodAttachment S e) (localMatch : wildCompatibility S e) :
    r.LevelForms norm := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  exact ⟨e,transferAtLevel.oneLevel (r := r.divisionPlace) (alg := r.completion.algebra)
    r.completion.model r.completion.norm_eq transfer good localMatch⟩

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
theorem odd_from_transfer
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (surface : Picard.SurfaceSupport B.a σ (Units.mk0 a sig.nonzero))
    {S : Set (LocalGroups.HeckeDataAt r.v)} {ι : PadicAlgCl 2 ≃+* ℂ}
    (transfer : LocalGroups.transferAtLevel (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model (FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
        (FiniteQuaternions.ordinary B)).points S)
    (good : LocalGroups.goodAttachment S ι)
    (localMatch : LocalGroups.wildCompatibility S ι)
    (mp : Affine.metaplectic (sig.diagonal m) B.a B.b) :
    Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  exact odd_one_level sig dim hd r (from_affine B _ ambient) (from_affine B _ plane)
    surface.fixed (r.level_of_transfer _ transfer good localMatch) (from_affine_meta B _ mp)

end
end ACSP.Arithmetic


