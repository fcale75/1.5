import ACSP.OneLevelGalois
import ACSP.QuaternionicTypeC
import ACSP.AlbertAllPlaces

/-! # Theorem B with the Galois theorem for a single complex eigenform -/
namespace ACSP.Arithmetic.RamifiedPrime
open NumberField Hermitian Hermitian.QuaternionModel FiniteQuaternions
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D}
    (r : RamifiedPrime B) (norm : B.NormTheorem)

local notation "J" => algebras B norm (ordinary B)

def LevelForms : Prop :=
  ∃ e : PadicAlgCl 2 ≃+* ℂ, LocalGroups.OneLevelGalois (J).points r.divisionPlace e

theorem LevelForms.complex (hd : B.definite) (h : r.LevelForms norm) : r.ComplexForms norm := by
  obtain ⟨e,h⟩ := h
  exact ⟨e,LocalGroups.OneLevelGalois.complex (J) hd norm h⟩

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

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries

open IntegralRows
open scoped Classical
local notation "d₀" => sig.diagonal m
local notation "C₀" => MonoidHom.ker (Principal.projection
  (IntegralRows.representation B (Fin 3 ⊕ Fin m) (sig.diagonal m)))
local notation "box" => standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)

variable [IsTotallyReal F]


set_option maxHeartbeats 4200000 in
include dim in
theorem odd_one_level
    (r : RamifiedPrime B)
    (ambient : TypeCCentrality B (sig.diagonal m) σ)
    (plane : TypeCCentrality B (sig.diagonal m ∘ Sum.inl) σ)
    (surface : Picard.FixedShimura B.a σ (Units.mk0 a sig.nonzero))
    (forms : r.LevelForms (PositiveNorms.model norms hd σ))
    (mp : TypeCMetaplectic B (sig.diagonal m)) :
    Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  exact odd_type_c sig dim hd r ambient plane surface (RamifiedPrime.LevelForms.complex r _ hd forms) mp

set_option maxHeartbeats 4800000 in
include dim in
theorem quaternionic_one_level
    (nonHamilton : ¬ Hamilton F D)
    (ambient : TypeCCentrality B (sig.diagonal m) σ)
    (plane : TypeCCentrality B (sig.diagonal m ∘ Sum.inl) σ)
    (binary : B.splitAway → TypeCCentrality B (firstTwo (sig.diagonal m ∘ Sum.inl)) σ)
    (surface : Picard.FixedShimura B.a σ (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B, r.LevelForms (PositiveNorms.model norms hd σ))
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityGenericComparison (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (mp : TypeCMetaplectic B (sig.diagonal m)) :
    Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀) := by
  refine quaternionic_type_c sig dim hd nonHamilton ambient plane binary surface ?_ other mp
  intro h
  obtain ⟨r,input⟩ := ramified h
  exact ⟨r,RamifiedPrime.LevelForms.complex r _ hd input⟩

end
end ACSP.Arithmetic

namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Kernel Cayley.Double
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {d : Fˣ} {σ : F →+* ℝ}

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable [IsTotallyReal F] (d σ)


open FiniteIsometries Detection
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
  FiniteIdeles.proper

structure AlbertLevelPlane (r : RamifiedPrime B) (norm : B.NormTheorem) : Prop where
  central : TypeCCentrality B (rowWeights d) σ
  surface : Picard.FixedShimura B.a σ d
  forms : r.LevelForms norm

variable {d σ} {r : RamifiedPrime B} {norm : B.NormTheorem}

omit [IsTotallyReal F] in
theorem AlbertLevelPlane.tame (hd : B.definite) (h : AlbertLevelPlane d σ r norm) :
    AlbertTamePlane d σ r norm :=
  ⟨h.central.rank hd,h.surface,RamifiedPrime.LevelForms.complex r norm hd h.forms⟩

end
end ACSP.Arithmetic

namespace ACSP.Arithmetic
open Module Topology Hermitian NumberField IsDedekindDomain Cayley Cayley.Double
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing LocalAlbert
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group
open Detection Kernel Hermitian.QuaternionModel AmbientPlane.LocalActions
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {F V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    (M : Composition F V) (d : Fˣ)
    (ξ : F →+* ℝ) (pos : ∀ ν : F →+* ℝ, ∀ x : V, x ≠ 0 → 0 < ν (M.norm x))

local notation "Pl" => HeightOneSpectrum (𝓞 F)
open scoped Quaternion
attribute [local instance] Composition.Subplane.ring
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation

set_option maxHeartbeats 950000 in
theorem albert_one_level
    (dim : finrank F V = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val) :
    ∃ w z : Pl, w ≠ z ∧ ∃ odd : (2 : 𝓞 F) ∉ w.asIdeal,
      (∃ r : z.adicCompletion F, r^2 = -algebraMap F (z.adicCompletion F) d.val) ∧
      (AlbertRankCentrality M d ξ pos z →
      (∀ A : Composition.Subplane M (algebraMap F (w.adicCompletion F)),
        AlbertLevelPlane d ξ (A.odd_at odd)
          ((QuadraticForms.reduced_norm F).model (A.definite (Fiber.positive_norm pos)) ξ)) →
      AlbertAllConclusion M d ξ pos) := by
  obtain ⟨w,z,ne,odd,sq,h⟩ := albert_all_places M d ξ pos dim neg other
  refine ⟨w,z,ne,odd,sq,fun central forms => h central ?_⟩
  exact fun A => (forms A).tame (A.definite (Fiber.positive_norm pos))

end
end ACSP.Arithmetic
