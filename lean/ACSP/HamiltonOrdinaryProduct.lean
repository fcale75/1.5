import ACSP.HamiltonChartComparison
import ACSP.EvaluationProductReflection
import ACSP.OddChartBilinear
import ACSP.FirstBundleFree

/-! # The product on ordinary classes and its value at zero -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory MonObj Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech Inversion.ProjectivePair.Cech.OddCohomology
open NumberField Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
open scoped Classical

variable {F I J k X₀ : Type} [Field F] [NumberField F] [Fintype I] [Field k] [CharP k 2]
    [AddCommGroup X₀] {W : TatePower F I k J} (q : TateQuotient W X₀)
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] {L : X.left.Modules}
    [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k]
    {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} {C : SquareClass O A}
    {ev : O →+* AddMonoid.End X₀}
    (G : CechData X L) (M : PicardModel C ev L)
set_option maxHeartbeats 3000000

namespace CechData

variable {P : Type} [AddCommGroup P] {inc₁ : P →+ X₀}
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {i : Y ⟶ X} [IsMonHom i] {N : Y.left.Modules}
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (S : SliceBundle M.points inc₁ i L N)

variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : I → Fˣ}
    {N₀ U W₀ Y₀ : Type} [AddCommGroup N₀] [Module k N₀]
    [AddCommGroup U] [Module k U] [AddCommGroup W₀] [Module k W₀]
    [AddCommGroup Y₀] [Module k Y₀]
    {E₀ : Evaluation k N₀ (OddCohomology.Limit G.cover L G.affine)}
    {act : Inversion.Action E₀ (B.hermitian d).group}
    {V : Inversion.Cover k} {Q : V.Square} {E' : Evaluation k U W₀}
    {s : U →ₗ[k] U} {r : act.Δ} {value : P → Y₀ →ₗ[k] k}


variable {D₁ : LocalFunctions.FirstBundle k P}
    {p : X ⟶ Y} [IsMonHom p] {split : i ≫ p = 𝟙 Y}
    {kill : ∀ x, M.points (.ofAdd (inc₁ x)) ≫ p = 1}
    {B₀ : BasisAtZero Y.hom N E}
    (K : S.ChartProduct p split kill E (D₁.functions.value D₁.M) B₀)

def ordinaryProduct :
    firstCohomology Y.hom E N →ₗ[k] D₁.Y →ₗ[k] ((G.levels q M).level 1).space :=
  let P := K.bilinear G.cover (affine_initial G.affine) G.line
  { toFun := fun z => (G.toInitial q M).toLinearMap.comp (P z)
    map_add' := fun x y => by rw [map_add,LinearMap.comp_add]
    map_smul' := fun c x => by rw [map_smul,LinearMap.comp_smul]; rfl }

theorem ordinary_value (z : firstCohomology Y.hom E N) (y : D₁.Y) :
    S.atOrigin G.cover E G.affine (G.ordinaryProduct q M E S K z y).val =
      K.row 0 y • inc E N S.levels 1 (fromBase E N S.levels 1 z) := by
  let a := SliceBundle.product p G.cover E (affine_initial G.affine) (K.multiply y) z
  change S.atOrigin G.cover E G.affine (inc G.cover L G.affine 1
    (fromBase G.cover L G.affine 1 a)) = _
  rw [S.atOrigin_initial]
  unfold a
  rw [K.restrict,map_smul,map_smul]

omit [CharP k 2] [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k] [IsMonHom i] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left] in
include G in
theorem unit_row : ∃ y, K.row 0 y = 1 := by
  obtain ⟨y,hy⟩ := D₁.nonzero_at 0
  obtain ⟨c,hc⟩ := K.normalize G.line 0
  have nz : K.row 0 y ≠ 0 := fun h => hy ((hc y).symm.trans (by rw [h,mul_zero]))
  exact ⟨(K.row 0 y)⁻¹ • y,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nz]⟩

end CechData
end
end ACSP.Arithmetic.HamiltonSplit

