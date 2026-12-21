import ACSP.DivisionNorm
import ACSP.PlaneFactors

/-!
# The local division algebra from the completed quaternion coefficients

The type below carries the multiplicative absolute value. The same
four coordinates with the regular representation norm are used for
all places in the adelic group.
-/
namespace ACSP.OddDivision
open Hermitian Hermitian.QuaternionModel Module
noncomputable section
variable {F D K : Type} [Field F] [DivisionRing D] [Algebra F D] [StarRing D]
    [NontriviallyNormedField K] {B : QuaternionModel F D}

structure CompletedDivision (B : QuaternionModel F D) (K : Type) [NontriviallyNormedField K] where
  σ : F →+* K
  division : NoZeroDivisors (B.Local σ)

namespace CompletedDivision
variable (R : CompletedDivision B K)

def Carrier := B.Local R.σ

instance ring : DivisionRing R.Carrier := by
  let := R.division
  let : IsDomain (B.Local R.σ) := NoZeroDivisors.to_isDomain _
  exact divisionRingOfFiniteDimensional K (B.Local R.σ)

instance conjugation : StarRing R.Carrier := inferInstanceAs (StarRing (B.Local R.σ))

instance algebra : Algebra K R.Carrier := inferInstanceAs (Algebra K (B.Local R.σ))


def model : QuaternionModel K R.Carrier := B.localModel R.σ

variable [CompleteSpace K] [IsUltrametricDist K] [CharZero K]

instance normed : NormedDivisionRing R.Carrier := R.model.divisionNorm
instance ultra : IsUltrametricDist R.Carrier := R.model.divisionUltra
instance norm_star : NormedStarGroup R.Carrier := R.model.divisionStar
instance normedAlgebra : NormedAlgebra K R.Carrier := R.model.divisionAlgebra
instance finite : FiniteDimensional K R.Carrier :=
  R.model.vector.finiteDimensional

instance complete : CompleteSpace R.Carrier := FiniteDimensional.complete K _
instance charZero : CharZero R.Carrier :=
  (RingHom.charZero_iff (algebraMap K R.Carrier).injective).mp inferInstance

theorem norm_eq (x : R.Carrier) : ‖x‖ = Real.sqrt ‖R.model.nrd x‖ := rfl

theorem norm_natCast (p : ℕ) : ‖(p : R.Carrier)‖ = ‖(p:K)‖ := by
  rw [← map_natCast (algebraMap K R.Carrier)]
  exact R.model.absolute_scalar _

def ramified {p : ℕ} (hp : p.Prime) (odd : Odd p) (small : ‖(p:K)‖ < 1) :
    Ramified B K R.Carrier where
  p := p
  prime := hp
  odd := odd
  decay := (R.norm_natCast p).trans_lt small
  σ := R.σ
  model := R.model
  fst := rfl
  snd := rfl

end CompletedDivision
end
end ACSP.OddDivision
