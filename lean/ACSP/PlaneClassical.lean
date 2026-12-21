import ACSP.PlaneFamily
import ACSP.DefiniteProduct

/-!
# Classical input for a fixed quaternion algebra

Reciprocity is fixed before the
split prime is chosen. Strong approximation and the classical comparison
refer to just one local splitting at a time.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D K A : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace PlaneCoordinates
variable {Y : AmbientPlane B d M} {P : LocalGroups.LocalNorms (F := F) L}
    {C : PlaneCoordinates r Y P}

open ClassSet

structure Definite (C : PlaneCoordinates r Y P) where
  reciprocity : FiniteIdeles.Reciprocity F

structure ClassicalAt (D₀ : C.Definite) {x : Place B ℚ_[t]} (s : C.SplitLine x) : Prop where
  strong : ∀ g ∈ P.norms.ν.ker, s.split.factor.proj g = 1 →
    g ∈ closure (Set.range fun u : unitary D =>
      s.split.factor.outside (C.points.diagonal (Unitary.toUnits u)))
  comparison : ∀ (a : ℚ_[t]ˣ) (U : OpenSubgroup L.H) (_ : IsCompact (U : Set L.H)),
    (∀ g, integralGL (PadicInt.subring t) g →
      s.split.factor.incl ((MulAut.conj (SplitCoordinates.dilation a)).symm g) ∈ U) →
    s.split.ComparisonAt D₀.reciprocity C.points.diagonal.range C.units U

namespace Family
variable {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]} (H : C.Family v)
    (D₀ : C.Definite) (cl : ∀ i, ClassicalAt D₀ (H.c i))

def definite (units : FiniteIdeles.Chevalley F)
    (cp : CompactSpace (P.norms.ν.ker ⧸ C.points.normOne.range)) (cl : ∀ i, ClassicalAt D₀ (H.c i)) : DefiniteProduct H.factors where
  L := L
  localNorms := P
  points := C.points
  E := ContinuousMulEquiv.refl _
  reciprocity := D₀.reciprocity
  units := units
  compact := cp
  div := C.units
  over := C.over
  atDivision _ := rfl
  split i := (H.c i).split
  distinct := H.away
  atSL := H.atSL
  strong i := (cl i).strong
  comparison i := (cl i).comparison

theorem norm_one (units : FiniteIdeles.Chevalley F)
    (cp : CompactSpace (P.norms.ν.ker ⧸ C.points.normOne.range)) :
    ((H.definite D₀ units cp cl).points.rational (H.definite D₀ units cp cl).E).range = C.points.normOne.range :=
  rfl

end Family
end PlaneCoordinates
end
end ACSP.Arithmetic
