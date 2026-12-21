import ACSP.HamiltonInitialFibers
import ACSP.FactorScaleProducts
import ACSP.FiberSystemAdjust

/-! # The initial product formula up to a scalar at each point suffices -/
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
    (H : FactorRestriction (A := act) r Q E' s (G.levels q M) D₁.Y)

theorem normalize_products
    (post : OddCohomology.Limit E N S.levels →ₗ[k] W₀)
    (origin : post.comp (S.atOrigin G.cover E G.affine) = H.res.classes)
    (initial : ∀ x, ∃ b : kˣ, ∀ z y, b.val • post (G.baseAt q M E S x (H.prod z y)) =
      D₁.functions.value D₁.M x y • H.incl.classes z) :
    ∃ a : kˣ, ∀ j : OddIndex, Nonempty (FiberTranslation (H.scaleProducts a.val) inc₁
      (D₁.functions.value D₁.M) j) := by
  choose b hb using initial
  refine ⟨b 0,fun j => ⟨(G.fibers q M E S).normalized (H.scaleProducts (b 0).val)
    post ?_ ?_ j⟩⟩
  · intro l u
    change post (G.fiberAt q M E S l 0 u) = H.res.classes u.val
    rw [G.fiber_zero]
    exact LinearMap.congr_fun origin u.val
  intro x
  refine ⟨b x * (b 0)⁻¹,fun h => by rw [h,mul_inv_cancel],fun z y => ?_⟩
  change _ • post (G.baseAt q M E S x (((b 0).val • H.prod) z y)) =
    _ • H.incl.classes z
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,
    ← mul_smul,← Units.val_mul,inv_mul_cancel_right,hb]

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
