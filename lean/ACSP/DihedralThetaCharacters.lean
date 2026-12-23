import ACSP.DihedralDuality
import ACSP.ThetaSpecialization
import ACSP.TheoremC
/-! # Geometric hypotheses of Theorem C with scheme-level theta duality -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.QuaternionModel Hermitian.Orders
open Inversion Inversion.ProjectivePair.Cech
variable {r : ℕ} [Fact r.Prime] {k : Type} [Field k] [CharP k r] [IsAlgClosed k]

theorem RationalInputs.from_theta_characters (inv : AbelianInvariants k)
    (central : TheoremB.arithmeticC ℚ) (surface : TheoremB.spectralInputs ℚ)
    (transfer : TheoremB.oddPlaceInputs ℚ) (mp : TheoremB.allPlacesC ℚ)
    (laws : AbelianLaws inv) (univ : poincareExistence k)
    (perfect : thetaCharacters k) (curve : Deuring r inv) : RationalInputs r k inv :=
  RationalInputs.from_duality inv central surface transfer mp laws univ
    (perfect.on_points r) curve

end ACSP.Arithmetic.Dihedral


