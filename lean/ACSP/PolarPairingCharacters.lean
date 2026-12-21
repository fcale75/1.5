import ACSP.PolarPicardKernel
import ACSP.CartierDualPointTest
import ACSP.ThetaProjectiveSections

/-! # Recovering perfectness of the intrinsic pairing from first-order characters -/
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


variable [IsCommMonObj C.overSpace] [CharP k 2] [AlgebraicGeometry.IsIntegral C.X] [IsProper C.p]
    [IsLocalRing D.R] (h : PicardIdentity C D line)
    {V : Type} [AddCommGroup V] [Module k V] (j : V ≃ₗ[k] C.H1)
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (b : Basis J k V)
local notation "e" => pairing C D line h

theorem matrix_pairing (t : Lift C D line) :
    let Q := projective C D line t j b (show (η[C.overSpace]).left ≫ C.p = 𝟙 _ from Over.w _)
    (Q.threeRings.point Q.lift rfl).pairing = e := by
  let Q := projective C D line t j b (show (η[C.overSpace]).left ≫ C.p = 𝟙 _ from Over.w _)
  let U := Q.threeRings
  let p := U.point Q.lift rfl
  let E := Q.sections
  have sq := congrArg E.σ p.law
  change E.σ (U.pull includeLeft Q.lift * U.pull includeRight Q.lift) =
    E.σ ((Q.extension (R₂)).scalar p.pairing *
      (U.pull includeRight Q.lift * U.pull includeLeft Q.lift)) at sq
  rw [map_mul,map_mul,map_mul,E.scalar,E.pull,E.pull,Matrix.smul_mul,Matrix.one_mul] at sq
  let M := (action C D line t j).matrix b
  let r := pairAction C D line t j includeLeft
  let s := pairAction C D line t j includeRight
  have tr := r.matrix_commutator s b (e) (commute C D line t) (pairing_value C D line h t)
  change M.map (includeLeft : D.R →ₐ[k] R₂) * M.map (includeRight : D.R →ₐ[k] R₂) =
    p.pairing.val • (M.map (includeRight : D.R →ₐ[k] R₂) * M.map (includeLeft : D.R →ₐ[k] R₂)) at sq
  have el : r.matrix b = M.map (includeLeft : D.R →ₐ[k] R₂) := specialize_matrix C D line t _ j b
  have er : s.matrix b = M.map (includeRight : D.R →ₐ[k] R₂) := specialize_matrix C D line t _ j b
  rw [← el,← er] at sq
  have unit : IsUnit M := C.shift_unit D.origin van pt j line t b
  have invert : IsUnit (s.matrix b * r.matrix b) := by
    rw [el,er]
    exact (unit.map (includeRight : D.R →ₐ[k] R₂).toRingHom.mapMatrix).mul
      (unit.map (includeLeft : D.R →ₐ[k] R₂).toRingHom.mapMatrix)
  obtain ⟨z,hz⟩ := invert
  have v := congrArg (fun q => q * z.inv) (sq.symm.trans tr)
  rw [Matrix.smul_mul,Matrix.smul_mul,← hz,z.val_inv] at v
  obtain ⟨i⟩ := ‹Nonempty J›
  apply Units.ext
  simpa using congrArg (fun w : Matrix J J (R₂) => w i i) v

include j b in
theorem multiplicative :
    Cartier.lift D.delta (e).val =
      Cartier.lift includeLeft (e).val * Cartier.lift includeRight (e).val := by
  obtain ⟨t⟩ := exists_lift C D line h
  rw [← matrix_pairing C D line h j b t]
  let Q := projective C D line t j b (show (η[C.overSpace]).left ≫ C.p = 𝟙 _ from Over.w _)
  exact (Q.threeRings.triple Q.lift rfl).bilinear

/-- Compare the characters as functions on the entire second kernel,
keeping just first order information in the first argument. -/
def Separates : Prop :=
  Function.Injective (Cartier.character (e).val (A := DualNumber k))

include j b in
theorem separates_iff [IsAlgClosed k] (only : Subsingleton (D.R →ₐ[k] k))
    (t : Lift C D line) : Separates C D line h ↔ Perfect C D line t := by
  rw [perfect_iff C D line h t]
  exact Cartier.dual_number_iff only D.origin D.delta (e)
    (multiplicative C D line h j b)

end
end ACSP.Inversion.UniversalShift
