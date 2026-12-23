import ACSP.DihedralPointSequence
import ACSP.DihedralOrderIsogeny
import ACSP.DihedralTracePullback
import ACSP.DihedralAuxiliaryComparison

/-! # The pullback square for the two integral representations -/
namespace ACSP.Hermitian.Orders.AuxiliaryOrder
open Matrix Inversion Arithmetic.Dihedral Form.UnitPair.Frame Module
noncomputable section
variable {D V C k : Type} [DivisionRing D] [StarRing D] [CharZero D]
    [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ}
    {r : ℕ} (A : AuxiliaryOrder D r) (F : P.Frame m)
    [Field k] [AddCommGroup C]
    {B : PicardAction (inclusion A.S) (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
    (U W : PullbackSpaces B k)
local notation "J" => Fin 3 ⊕ Fin m
local notation "ι" => inclusion A.S
local notation "Δ" => F.levelTwo (ι)
local notation "mat" => F.integralRep (ι)
local notation "β" => Matrix.scalar (Fin 3 ⊕ Fin m) A.b
local notation "L" => R.bundle
local notation "Lₚ" => A.p • R.bundle

theorem power_invariant (n : ℕ) (g : Δ) : B.pull ((mat) g) (n • L) = n • L := by
  rw [map_nsmul,R.invariant]

def onFirst := U.representation (mat) (R.invariant F)

def onPower := U.representation (mat) (A.power_invariant F R A.p)

def betaPull : U.space L →ₗ[k] U.space (Lₚ) := U.pull (β) (A.pull_power R)

theorem beta_square (g : A.common F) (z : U.space L) :
    A.onPower F R U g.val (A.betaPull R U z) =
      A.betaPull R U (A.onFirst F R U (A.other F g) z) :=
  U.intertwine (mat) (R.invariant F) (A.power_invariant F R A.p)
    (β) (A.pull_power R) g.val (A.other F g) (A.commute_matrix F g) z

variable {G : Type} [AddCommGroup G] [Module k G] (E : OriginSequence U W R.bundle G)
    (zero : ∀ x, E.ev x = 0)

def onEvaluation (zero : ∀ x, E.ev x = 0) : Action (E.evaluation zero) H.group :=
  E.action zero (Δ) (mat) (R.invariant F)

theorem onEvaluation_classes (g : Δ) (x : U.space L) :
    (A.onEvaluation F R U W E zero).classes g x = A.onFirst F R U g x := rfl

theorem onEvaluation_middle (g : Δ) (x : W.space L) :
    (A.onEvaluation F R U W E zero).middle g x =
      W.pull ((mat) g⁻¹) (R.invariant F g⁻¹) x := rfl

end
end ACSP.Hermitian.Orders.AuxiliaryOrder
