import ACSP.HamiltonOrdinaryProduct

/-! # Determining the two actions from products on ordinary cohomology -/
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

local notation "P₀" => ordinaryProduct q G M E S K
open LocalFunctions

def ProductActions (r c : act.Δ) : Prop :=
  (∀ z, ∃ w, ∀ y, act.classes r ((P₀) z y).val = ((P₀) w y).val) ∧
  ∃ (a : P → kˣ) (h : D₁.functions.RegularChange (pullFrame D₁.M Neg.neg) D₁.M a),
    ∀ z y, act.classes c ((P₀) z y).val = ((P₀) z (D₁.liftNegative h y)).val

variable [IsCommMonObj Y] (et : LocalFrameMap.oddEtale Y)
    {E₁ : Evaluation k U (OddCohomology.Limit E N S.levels)}
    (R : Inversion.Pull E₀ E₁ (act.middle r).toLinearMap s)
    (J₀ : Inversion.Pull Q.seq E₁ V.onIdeal s)
    (base : V.H ≃ₗ[k] firstCohomology Y.hom E N)
    (incl : ∀ z, inc E N S.levels 1 (fromBase E N S.levels 1 (base z)) = J₀.classes z)
    (origin : R.classes = S.atOrigin G.cover E G.affine)

include et incl origin in
theorem chart_actions (c : act.Δ) (act₀ : G.ProductActions q M E S K (act := act) r c)
    (fix : ∀ x, R.middle (act.middle c x) = R.middle x) :
    ∃ H : FactorRestriction (A := act) r Q E₁ s (G.levels q M) D₁.Y,
      H.FirstInversion c ∧ Nonempty (G.ChartComparison q M E S H p split kill B₀) := by
  have inj : Function.Injective J₀.classes := by
    intro x y h
    rw [← incl,← incl] at h
    exact base.injective ((fromBase_bijective E N S.levels).1
      (inc_injective E N S.levels et S.line 1 h))
  obtain ⟨y₀,hy⟩ := G.unit_row M E S K
  let prod := (P₀).comp base.toLinearMap
  have stable : ∀ z, ∃ w, ∀ y, act.classes r (prod z y).val = (prod w y).val := by
    intro z
    obtain ⟨w,hw⟩ := act₀.1 (base z)
    obtain ⟨u,rfl⟩ := base.surjective w
    exact ⟨u,hw⟩
  have ev : ∀ z, R.classes (prod z y₀).val = J₀.classes z := by
    intro z
    rw [origin]
    exact (G.ordinary_value q M E S K (base z) y₀).trans (by rw [hy,one_smul,incl])
  let H : FactorRestriction (A := act) r Q E₁ s (G.levels q M) D₁.Y :=
    ⟨R,J₀,prod,R.reflection J₀ (fun z y => (prod z y).val) stable inj y₀ ev⟩
  obtain ⟨a,h,hc⟩ := act₀.2
  refine ⟨H,⟨fix,a,h,fun z y => hc (base z) y⟩,⟨?_⟩⟩
  exact ⟨K,LinearMap.id,origin.symm,base.toLinearMap,incl,fun _ _ => rfl⟩

end CechData
end
end ACSP.Arithmetic.HamiltonSplit

