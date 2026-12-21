import ACSP.UniversalShift

/-! # The projective matrix from a single bundle isomorphism -/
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

variable (t : Lift C D line) (i : D.R →ₐ[k] D.R ⊗[k] D.R)

variable [CharP k 2] {V : Type} [AddCommGroup V] [Module k V]
    (j : V ≃ₗ[k] C.H1) {J : Type} [Fintype J] [DecidableEq J] (b : Basis J k V)

abbrev action := C.shiftOperator D.origin van pt j line t
abbrev pairAction (i : D.R →ₐ[k] D.R ⊗[k] D.R) :=
  C.shiftOperator orig van₂ (change i ≫ pt) j line
    (C.shiftExtension D.origin orig van van₂ pt i t)

theorem specialize_matrix :
    (pairAction C D line t j i).matrix b = ((action C D line t j).matrix b).map i :=
  C.shift_matrix D.origin orig van van₂ pt j line t b i

omit [CharP k 2] in
theorem onSquare_iso : IsIso (onSquare C D line t i).lift :=
  C.shiftMap_iso orig van₂ (change i ≫ pt) (C.shiftExtension D.origin orig van van₂ pt i t)

variable [AlgebraicGeometry.IsIntegral C.X] [IsProper C.p]
    {o : Spec (CommRingCat.of k) ⟶ C.X} (rat : o ≫ C.p = 𝟙 _)

include rat in
theorem product :
    ∃ a : (R₂)ˣ, ((action C D line t j).matrix b).map (includeLeft : D.R →ₐ[k] R₂) *
      ((action C D line t j).matrix b).map (includeRight : D.R →ₐ[k] R₂) =
      a.val • ((action C D line t j).matrix b).map D.delta := by
  rw [← specialize_matrix C D line t includeLeft j b,← specialize_matrix C D line t includeRight j b]
  simp only [← specialize_matrix C D line t D.delta j b]
  let P := C.scalarProduct orig j line van₂ rat
  exact BaseChange.Operator.matrix_product (pairAction C D line t j includeLeft)
    (pairAction C D line t j includeRight) (pairAction C D line t j D.delta)
    (C.line_after_change line _) P.bijective (onSquare_iso C D line t _)
    (onSquare_iso C D line t _) (onSquare_iso C D line t _) (sum C D line t) b

def projective (rat : o ≫ C.p = 𝟙 _) : ProjectiveTheta D J where
  M := (C.shift_unit D.origin van pt j line t b).unit
  law := by
    obtain ⟨a,eq⟩ := product C D line t j b rat
    refine ⟨a,Units.ext ?_⟩
    let M := (action C D line t j).matrix b
    change M.map (includeLeft : D.R →ₐ[k] R₂) * M.map (includeRight : D.R →ₐ[k] R₂) =
      Matrix.scalar J a.val * M.map D.delta
    rw [Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,Matrix.smul_mul,Matrix.one_mul]
    exact eq

include rat in
theorem test [IsCommMonObj C.overSpace] [Nonempty J] (perfect : Perfect C D line t) :
    MatrixTest D (projective C D line t j b rat).M.val := by
  obtain ⟨a,rel,inj⟩ := perfect
  intro u eq f _ zero
  let M := (action C D line t j).matrix b
  let r := pairAction C D line t j includeLeft
  let s := pairAction C D line t j includeRight
  have tr := r.matrix_commutator s b a (commute C D line t) rel
  change M.map (includeLeft : D.R →ₐ[k] R₂) * M.map (includeRight : D.R →ₐ[k] R₂) =
    u.val • (M.map (includeRight : D.R →ₐ[k] R₂) * M.map (includeLeft : D.R →ₐ[k] R₂)) at eq
  have el : r.matrix b = M.map (includeLeft : D.R →ₐ[k] R₂) := specialize_matrix C D line t _ j b
  have er : s.matrix b = M.map (includeRight : D.R →ₐ[k] R₂) := specialize_matrix C D line t _ j b
  rw [← el,← er] at eq
  have unit : IsUnit M := C.shift_unit D.origin van pt j line t b
  have invert : IsUnit (s.matrix b * r.matrix b) := by
    rw [el,er]
    exact (unit.map (includeRight : D.R →ₐ[k] R₂).toRingHom.mapMatrix).mul
      (unit.map (includeLeft : D.R →ₐ[k] R₂).toRingHom.mapMatrix)
  obtain ⟨z,hz⟩ := invert
  have e := congrArg (fun q => q * z.inv) (tr.symm.trans eq)
  rw [Matrix.smul_mul,Matrix.smul_mul,← hz,z.val_inv] at e
  obtain ⟨p⟩ := ‹Nonempty J›
  have same : a.val = u.val := by simpa using congrArg (fun w : Matrix J J (R₂) => w p p) e
  apply inj
  change contract f a.val = contract (0 : D.R →ₗ[k] k) a.val
  rw [same,zero]
  simp [contract]

end
end ACSP.Inversion.UniversalShift
