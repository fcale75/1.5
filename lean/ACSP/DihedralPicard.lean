import ACSP.LineHomEvaluation
import ACSP.DihedralRationalPair

/-! # The Picard group construction also applies to the odd characteristic argument -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.QuaternionModel Hermitian.Orders
open Inversion Inversion.ProjectivePair.Cech
variable {r : ℕ} [Fact r.Prime] {k : Type} [Field k] [CharP k r] [IsAlgClosed k]

theorem RationalInputs.from_representability (inv : AbelianInvariants k)
    (central : TheoremB.arithmeticC ℚ) (surface : TheoremB.spectralInputs ℚ)
    (transfer : TheoremB.oddPlaceInputs ℚ) (mp : TheoremB.allPlacesC ℚ)
    (laws : AbelianLaws inv) (univ : poincareExistence k) (closed : principalClosed inv)
    (perfect : pointPerfection k) (curve : Deuring r inv) : RationalInputs r k inv :=
  ⟨central,surface,transfer,mp,laws,LineHom.picardGroupFunctor.varieties univ,closed,
    perfect,curve⟩

end ACSP.Arithmetic.Dihedral
