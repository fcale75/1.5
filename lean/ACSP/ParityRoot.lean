import ACSP.ParityOddPlace
import ACSP.RootAtPlace

/-! # A splitting condition on the decomposition group gives the square in the residue field -/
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

open IsLocalRing
local notation "κᵥ" => ResidueField (v.adicCompletionIntegers F)
namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ) (c : Integral B v)
    (odd : (2 : 𝓞 F) ∉ v.asIdeal)


theorem split (β : Dˣ) (h : integralGL (Oᵥ).toSubring (twistMatrix J c d β)) (f : ℕ)
    (C : FiniteIdeles.Reciprocity F) {ε : TwoLines.Quadratic (Galois F)}
    (root : RootCharacter ε (radicand B f β)) (triv : ∀ g, ε (C.decomposition v g) = 1) :
    ∃ u : (place J d c odd).F, u ≠ 0 ∧
      -(((2^f : ℕ):(place J d c odd).F) * (place J d c odd).red
        (matrix J d c odd β h).a.val) = u^2 := by
  apply (place J d c odd).split_root f (matrix J d c odd β h) (C.completion v)
    root triv (two v odd)
  change algebraMap F Kᵥ (-2^f * B.nrd β.val) =
    -((2 : Kᵥ)^f * (twistMatrix J c d β).val.det)
  rw [map_mul,map_neg,map_pow,map_ofNat,neg_mul,twistMatrix_det]

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

