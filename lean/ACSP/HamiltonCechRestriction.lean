import ACSP.HamiltonCechShift
import ACSP.OddSliceLimit

/-! # Restriction in the direct limit and the initial product identity suffice -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair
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
set_option maxHeartbeats 1200000

namespace CechData

variable {P : Type} [AddCommGroup P] {inc₁ : P →+ X₀}
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {i : Y ⟶ X} [IsMonHom i] {N : Y.left.Modules}
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (S : SliceBundle M.points inc₁ i L N)

theorem fiber_zero (j : OddIndex) (z : ((G.levels q M).level j).space) :
    G.fiberAt q M E S j 0 z = S.atOrigin G.cover E G.affine z.val := by
  obtain ⟨b,rfl⟩ := (G.toLevel q M j).surjective z
  rw [fiberAt,LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact (S.atOrigin_inc G.cover E G.affine j b).symm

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

def translation (H : FactorRestriction (A := act) r Q E' s (G.levels q M) Y₀)
    (post : OddCohomology.Limit E N S.levels →ₗ[k] W₀)
    (origin : post.comp (S.atOrigin G.cover E G.affine) = H.res.classes)
    (initial : ∀ x z y, post (G.baseAt q M E S x (H.prod z y)) =
      value x y • H.incl.classes z)
    (j : OddIndex) : FiberTranslation H inc₁ value j := by
  apply FiberSystem.translation H (G.fibers q M E S) post _ initial j
  intro l u
  change post (G.fiberAt q M E S l 0 u) = _
  rw [G.fiber_zero]
  exact LinearMap.congr_fun origin u.val

end CechData

end
end ACSP.Arithmetic.HamiltonSplit

