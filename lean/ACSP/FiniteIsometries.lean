import ACSP.IntegralCoefficients

/-!
# The isometry groups in the finite adeles

Use the stabilizer of the standard lattice at every prime. Where both
parameters of the quaternion algebra are integral this is the subgroup
of matrices with integral entries and integral inverse.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {I : Type} [Fintype I] [DecidableEq I] (d : I → Fˣ) (v : HeightOneSpectrum (𝓞 F))
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Dᵥ" => B.completed v

namespace FiniteIsometries
open IntegralCoefficients
local notation "C" => B.localModel (algebraMap F (v.adicCompletion F))
local notation "a" => localDiagonal d (algebraMap F (v.adicCompletion F))

abbrev points := LocalIsometry C a

theorem disconnected_at : TotallyDisconnectedSpace (points B d v) := by
  have : TotallyDisconnectedSpace Dᵥ := disconnected B v
  infer_instance

theorem countable_at : SigmaCompactSpace (points B d v) := by
  have : SigmaCompactSpace Dᵥ := countable_compact B v
  infer_instance

def integral : OpenSubgroup (points B d v) :=
  LocalIsometry.level C a (IntegralCoefficients.lattice B v) (opened B v) (IntegralCoefficients.compact B v)

theorem compact_at : CompactSpace (integral B d v) :=
  LocalIsometry.level_compact C a (IntegralCoefficients.lattice B v) (LocalAlgebras.integral_zero _)
    (LocalAlgebras.integral_one _) (opened B v) (IntegralCoefficients.compact B v)

def groups : LocalGroups Pl where
  G := points B d
  td := disconnected_at B d
  sc := countable_at B d
  K := integral B d
  compact := compact_at B d

def factors : IsometryFactors B d (groups B d) where
  model v := LocalIsometry.model (B.localModel (algebraMap F (v.adicCompletion F)))
    (localDiagonal d (algebraMap F (v.adicCompletion F)))
  topology _ := LocalIsometry.inducing _ _

theorem standard : (factors B d).standard := by
  filter_upwards [ring_almost_everywhere B] with w mul
  exact LocalIsometry.integral_iff (B.localModel (algebraMap F (w.adicCompletion F)))
    (localDiagonal d (algebraMap F (w.adicCompletion F))) (IntegralCoefficients.lattice B w)
    (LocalAlgebras.integral_zero _) (LocalAlgebras.integral_one _) (IntegralCoefficients.add B w) mul

def diagonal := (factors B d).diagonal (standard B d)

end FiniteIsometries
end
end ACSP.Arithmetic
