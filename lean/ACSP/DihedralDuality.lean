import ACSP.PrimePolarization
import ACSP.DihedralPicard
import ACSP.DihedralRationalPair

/-! # Inputs for Theorem C from duality without a separate immersion hypothesis -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.QuaternionModel Hermitian.Orders
open Inversion Inversion.ProjectivePair.Cech
variable {r : ℕ} [Fact r.Prime] {k : Type} [Field k] [CharP k r] [IsAlgClosed k]

theorem RationalInputs.from_duality (inv : AbelianInvariants k)
    (central : TheoremB.arithmeticC ℚ) (surface : TheoremB.spectralInputs ℚ)
    (transfer : TheoremB.oddPlaceInputs ℚ) (mp : TheoremB.allPlacesC ℚ)
    (laws : AbelianLaws inv) (univ : poincareExistence k)
    (perfect : pointPerfection k) (curve : Deuring r inv) : RationalInputs r k inv :=
  RationalInputs.from_representability inv central surface transfer mp laws univ
    (laws.prime_principalClosed r) perfect curve

end ACSP.Arithmetic.Dihedral

