import ACSP.DihedralTranslateSquare

/-! # The theta action and the splitting over the kernel -/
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

open scoped Matrix.Module
variable {T Y : Type} [Group T] [AddCommGroup Y] [Module A.S Y]
    (O : ThetaOperators k (U.space (A.p • R.bundle)) T ((Fin 3 ⊕ Fin m) → Y))
variable [Nontrivial (U.space (A.p • R.bundle))] (sq : A.translationSquares R U O)
    (kill : ∀ y : Y, A.p • y = 0)

omit [CharZero D] [Module A.S Y] in
theorem killed_product (kill : ∀ y : Y, A.p • y = 0) (x : (J) → Y) : A.p • x = 0 := by
  funext i
  exact kill (x i)

def productTheta (sq : A.translationSquares R U O) (kill : ∀ y : Y, A.p • y = 0) :
    OddTheta A.p k (U.space (Lₚ)) T ((J) → Y) :=
  ThetaOperators.oddTheta (A.minus_transports R U O sq) A.prime_odd
    (A.killed_product (m := m) kill)

theorem product_lift (g : Δ) :
    Nonempty ((A.productTheta R U O sq kill).LiftOver
      (A.onPower F R U g) (F.productAction (ι) Y g)) :=
  ⟨ThetaOperators.inducedLift _ _ _ (A.level_transports F R U O sq g)
    (A.inversion_level F R U g)⟩

def productDeck {z : U.space L} (nz : A.betaPull R U z ≠ 0) :
    (A.productTheta R U O sq kill).Deck (IntegralSplit.betaKernel A (J) Y) (A.betaPull R U z) :=
  ThetaOperators.fixesImage.deck _ _ _ (A.beta_fixed R U O sq) nz
    (fun x => ⟨_,A.inversion_beta R U x⟩)


end
end ACSP.Hermitian.Orders.AuxiliaryOrder
