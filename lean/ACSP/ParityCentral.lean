import ACSP.ParityRegular
import ACSP.IdeleUnits

/-! # Extending the functions to trivial central character -/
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

open TwoLines FiniteIdeles

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ) (β : Dˣ)
    {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A : Set (HeightOneSpectrum (𝓞 F))}


def kernel (r : Pl) : NormKernel P.norms.ν J.points.diagonal.range
    J.points.normOne.range P.norms.ν.ker.subtype where
  emb := IsEmbedding.subtypeVal
  kernel := Subgroup.range_subtype _
  points := (J.points.rational_range (ContinuousMulEquiv.refl _) r).symm
  classes := norm_classes J J.compact_normOne
  K := (FiniteIdeles.integral F).units.map J.points.scalar
  compact := isCompact_iff_compactSpace.mp ((integral_units F).image J.points.scalar_continuous)
  central := le_trans (Subgroup.map_le_range _ _) J.points.central

theorem scalars : Scalars P.norms.ν J.points.diagonal.range (data F).δ J.points.scalar where
  central := J.points.central
  square := scalar_square J
  rational := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(J.points.rational_norm x).symm⟩
  scalar b := ⟨_,(J.points.scalars.rational b).symm⟩

def normPlaces (P : LocalGroups.LocalNorms (F := F) L) (fin : A.Finite)
    (tests : SquareTests (fun q => (component q).comp (data F).δ) A) :
    NormPlaces (P := fun q : Pl => q.adicCompletion F) P.norms.ν (data F).δ component A where
  val := FiniteIdeles.val
  agrees := FiniteIdeles.agrees
  lc q := (locally_constant q).comp_continuous P.norms.continuous
  ct q _ := (FiniteIdeles.eval_continuous q).comp P.norms.continuous
  finite := fin
  tests := tests

theorem closed (P : LocalGroups.LocalNorms (F := F) L) :
    IsClosed (P.norms.ν.ker : Set L.H) := by
  have := separated F
  exact isClosed_eq P.norms.continuous continuous_const

theorem bounded (r : Pl) (x : 𝔸ᶠ[F]ˣ) (h : ∀ q, FiniteIdeles.val q x = 1) :
    J.points.scalar x ∈ (kernel J r).K :=
  ⟨x,(units_iff x).mpr h,rfl⟩

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

