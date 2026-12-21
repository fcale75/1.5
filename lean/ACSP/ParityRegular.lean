import ACSP.ParityRoot
import ACSP.ParitySpherical
import ACSP.ParitySupport

/-! # Only finitely many exclusions depend on the quaternion and the two spaces -/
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


structure RegularAt (W : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)) (v : Pl) : Prop where
  reg : regularAt B v
  full : ∀ c : Integral B v, standardAt J d c
  int : ∀ c : Integral B v, integralGL (v.adicCompletionIntegers F).toSubring (twistMatrix J c d β)
  sph : ∀ c : Integral B v, (place J d c reg.1).Spherical W.subtype

theorem regular_almost (fd : FiniteDimensional (Coeff 2) W)
    (le : W ≤ Balls.functions (Coeff 2) J.points.normOne.range) :
    ∀ᶠ v : Pl in cofinite, RegularAt J d β W v := by
  filter_upwards [almost_odd,splittings B,standard_almost J d,twistMatrix_integral J d β,
    spherical J d fd le] with v odd sp full int fix
  exact ⟨⟨odd,sp⟩,full,int,fun c => fix c odd⟩

def places (reg : ∀ q : A, RegularAt J d β W q.val) (q : A) :
    Balls.OddPlace P.norms.ν.ker (Coeff 2) J.points.normOne.range :=
  place J d (reg q).reg.2.some (reg q).reg.1

def matrices (reg : ∀ q : A, RegularAt J d β W q.val) (q : A) :
    (places J d β reg q).MatrixAt (twistBy J β) :=
  matrix J d (reg q).reg.2.some (reg q).reg.1 β ((reg q).int _)

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

