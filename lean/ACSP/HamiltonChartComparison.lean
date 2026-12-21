import ACSP.OddChartProduct
import ACSP.HamiltonNormalizeProducts
import ACSP.OddAffineInitial

/-! # The odd-level fiber formulas from multiplication by sections at level one -/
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
    (H : FactorRestriction (A := act) r Q E' s (G.levels q M) D₁.Y)

variable (p : X ⟶ Y) [IsMonHom p] (split : i ≫ p = 𝟙 Y)
    (kill : ∀ x, M.points (.ofAdd (inc₁ x)) ≫ p = 1)

structure ChartComparison (B₀ : BasisAtZero Y.hom N E) where
  chart : S.ChartProduct p split kill E (D₁.functions.value D₁.M) B₀
  post : OddCohomology.Limit E N S.levels →ₗ[k] W₀
  origin : post.comp (S.atOrigin G.cover E G.affine) = H.res.classes
  base : V.H →ₗ[k] firstCohomology Y.hom E N
  inclusion : ∀ z, post (OddCohomology.inc E N S.levels 1
    (fromBase E N S.levels 1 (base z))) = H.incl.classes z
  product : ∀ z y, H.prod z y = G.toInitial q M
    (SliceBundle.product p G.cover E (affine_initial G.affine) (chart.multiply y) (base z))

variable {B₀ : BasisAtZero Y.hom N E}
    (K : G.ChartComparison q M E S H p split kill B₀)

include K in
theorem chart_initial (x : P) (z : V.H) (y : D₁.Y) :
    K.post (G.baseAt q M E S x (H.prod z y)) = K.chart.row x y • H.incl.classes z := by
  rw [K.product,baseAt]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rw [K.chart.restrict,map_smul,map_smul,map_smul,K.inclusion]

include K in
theorem chart_fibers {g : act.Δ} (first : H.FirstInversion g) :
    ∃ T : FactorRestriction (A := act) r Q E' s (G.levels q M) D₁.Y,
      T.FirstInversion g ∧ ∀ j : OddIndex, j.n.Prime →
        Nonempty (FiberTranslation T inc₁ (D₁.functions.value D₁.M) j) := by
  have initial (x : P) : ∃ b : kˣ, ∀ z y, b.val • K.post (G.baseAt q M E S x (H.prod z y)) =
      D₁.functions.value D₁.M x y • H.incl.classes z := by
    obtain ⟨b,hb⟩ := K.chart.normalize G.line x
    refine ⟨b,fun z y => ?_⟩
    rw [G.chart_initial q M E S H p split kill K,← mul_smul,hb]
  obtain ⟨a,ha⟩ := G.normalize_products q M E S H K.post K.origin initial
  exact ⟨H.scaleProducts a.val,FactorRestriction.FirstInversion.scaleProducts H g first a.val,
    fun j _ => ha j⟩

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
