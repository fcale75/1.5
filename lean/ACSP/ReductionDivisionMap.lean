import ACSP.CompletedDivision
import ACSP.ParityReduction
import ACSP.DivisionConjugation

/-! # The compact norm-one group of the completed division algebra -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open IsLocalRing
local notation "Oᵣ" => r.adicCompletionIntegers F
namespace DivisionReduction
variable (h : B.divisionAt r) (two : (2 : 𝓞 F) ∈ r.asIdeal)

def completion (h : B.divisionAt r) : CompletedDivision B Kᵣ :=
  ⟨algebraMap F Kᵣ,h⟩

local notation "A" => CompletedDivision.Carrier (completion h)
local notation "C" => CompletedDivision.model (completion h)

def coordinates : A ≃ₐ[Kᵣ] Dᵣ := (C).equiv

private theorem ct {P Q : Type} [NontriviallyNormedField P] [CompleteSpace P]
    [NormedRing Q] [NormedAlgebra P Q] [FiniteDimensional P Q] [StarRing Q]
    (M : QuaternionModel P Q) : Continuous M.equiv :=
  M.equiv.toLinearEquiv.toContinuousLinearEquiv.continuous

def units : (A)ˣ ≃* (Dᵣ)ˣ := Units.mapEquiv (coordinates h).toMulEquiv

def lift : unitary A →* (Dᵣ)ˣ := (units h).toMonoidHom.comp Unitary.toUnits

theorem lift_ct : Continuous (lift h) := by
  have f : Continuous (units h) :=
    Units.continuous_map (f := (coordinates h).toRingEquiv.toMonoidHom) (ct C)
  have c : Continuous (Unitary.toUnits (R := A)) :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val,continuous_star.comp continuous_subtype_val⟩
  exact f.comp c

theorem lift_norm (g : unitary A) : FiniteQuaternions.norm B r (lift h g) = 1 := by
  apply Units.ext
  change (C).nrd g.val = 1
  exact congrArg Units.val (LocalGroups.Points.unitary_norm (B := C) g)

theorem norm_eq (b : (Dᵣ)ˣ) :
    ‖((units h).symm b).val‖ = Real.sqrt ‖FiniteQuaternions.reduced B r b.val‖ := by
  rw [CompletedDivision.norm_eq]
  have e : (C).equiv ((units h).symm b).val = b.val :=
    congrArg Units.val ((units h).apply_symm_apply b)
  rw [nrd,e]
  rfl

theorem proper : ProperSpace A := FiniteDimensional.proper Kᵣ A

include two in
theorem small : ‖(2:A)‖ < 1 := by
  have s := (FinitePlace.norm_lt_one_iff_mem F r _).mpr two
  change ‖algebraMap F Kᵣ (algebraMap (𝓞 F) F (2 : 𝓞 F))‖ < 1 at s
  rw [map_ofNat,map_ofNat] at s
  simpa only [Nat.cast_ofNat] using ((completion h).norm_natCast 2).trans_lt
    (by simpa only [Nat.cast_ofNat] using s)

end DivisionReduction

end FiniteIsometries
end
end ACSP.Arithmetic

