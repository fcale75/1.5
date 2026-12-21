import ACSP.ShiftCohomology
import ACSP.ProjectiveTheta

/-! # The universal translation and the two pullbacks of its lift -/
namespace ACSP.Inversion.UniversalShift
open AlgebraicGeometry CategoryTheory MonObj Module TensorProduct
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace
open ACSP.TwoLines.FiniteKernel KernelCoordinates ThetaScheme
open Algebra.TensorProduct (includeLeft includeRight productMap)
noncomputable section
variable {k : Type} [Field k] (C : FirstSpace k) [GrpObj C.overSpace]
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {φ : C.overSpace ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    (line : LocalFrameMap.locallyFreeOne C.L)
local notation "R₂" => D.R ⊗[k] D.R
local notation "orig" => productMap D.origin D.origin
local notation "van" => C.scalarAcyclic line D.R
local notation "van₂" => C.scalarAcyclic line (R₂)
local notation "pt" => Subtype.val (universal D)
set_option maxHeartbeats 4000000

abbrev Lift := C.ShiftIso D.origin van pt

variable (t : Lift C D line) (i : D.R →ₐ[k] R₂)

def onSquare (t : Lift C D line) (i : D.R →ₐ[k] R₂) :=
  C.shiftMap orig van₂ (change i ≫ pt) (C.shiftExtension D.origin orig van van₂ pt i t)

abbrev first := onSquare C D line t includeLeft
abbrev second := onSquare C D line t includeRight

theorem sum : (first C D line t).f ≫ (second C D line t).f = (onSquare C D line t D.delta).f := by
  have eq : change D.delta ≫ pt = (change includeLeft ≫ pt) * (change includeRight ≫ pt) :=
    congrArg Subtype.val (universal_sum D)
  exact congrArg (fun f : (C.overAlgebra orig van₂).overSpace ⟶ (C.overAlgebra orig van₂).overSpace =>
    f.left) ((C.shift_mul orig van₂ _ _).trans (congrArg (C.shift orig van₂) eq.symm))

variable [IsCommMonObj C.overSpace]

theorem commute : (first C D line t).f ≫ (second C D line t).f =
    (second C D line t).f ≫ (first C D line t).f := by
  let x := change (includeLeft : D.R →ₐ[k] R₂) ≫ pt
  let y := change (includeRight : D.R →ₐ[k] R₂) ≫ pt
  have eq : C.shift orig van₂ x ≫ C.shift orig van₂ y =
      C.shift orig van₂ y ≫ C.shift orig van₂ x := by
    rw [shift_mul,shift_mul,_root_.mul_comm x y]
  exact congrArg (fun f : (C.overAlgebra orig van₂).overSpace ⟶ (C.overAlgebra orig van₂).overSpace =>
    f.left) eq

/-- The commutator of the two pullbacks is a perfect pairing on the kernel.
This is the only assertion about the theta group used here. -/
def Perfect : Prop :=
  let r := first C D line t
  let s := second C D line t
  ∃ a : (R₂)ˣ, s.above r (commute C D line t) =
    (C.fromScalars orig van₂).multiply a.val ≫ r.above s rfl ∧
      Function.Injective (fun f : D.R →ₗ[k] k => contract f a.val)

end
end ACSP.Inversion.UniversalShift
