import ACSP.CompletedDivision
import ACSP.SelectPlane

/-! # The local division model for each selected plane -/
namespace ACSP.Cayley.Composition.Subplane
open OddDivision Hermitian
attribute [local instance] ring
noncomputable section

variable {F V K : Type} [Field F] [NonAssocRing V] [Module F V] [StarRing V]
    {M : Composition F V} [NontriviallyNormedField K] {σ : F →+* K}
    (P : Subplane M σ)

def completion : CompletedDivision P.toPair.model K where
  σ := σ
  division := P.division

variable [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
    {p : ℕ} (prime : p.Prime) (odd : Odd p) (small : ‖(p:K)‖ < 1)

def ramified : Ramified P.toPair.model K P.completion.Carrier :=
  P.completion.ramified prime odd small

theorem ramified_norm (x : P.completion.Carrier) :
    ‖x‖ = Real.sqrt ‖(P.ramified prime odd small).model.nrd x‖ := rfl

end
end ACSP.Cayley.Composition.Subplane
