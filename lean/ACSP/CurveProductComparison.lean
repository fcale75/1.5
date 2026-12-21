import ACSP.CoordinateDescent
import ACSP.DeckCurveCoordinates

/-! # It suffices to identify the pullback of dual points on the original product -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Topology NumberField IsDedekindDomain Filter Inversion
open HamiltonCurve Pole PrimeTate
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)
set_option maxHeartbeats 1800000

open LocalFrameMap
variable [IsAlgClosed k] {A Y : Over (Spec (CommRingCat.of k))}
    [GrpObj A] [GrpObj Y] [IsCommMonObj Y]
    [IsProper A.hom] [IsProper Y.hom] [AlgebraicGeometry.IsReduced Y.left]
    (π₀ : Y ⟶ A) [IsMonHom π₀] [AlgebraicGeometry.Flat π₀.left]
    (U : Multiplicative (J → Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    (u : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A))
    (onPts : ∀ z : J → Points k, U (.ofAdd z) ≫ π₀ = u (.ofAdd (q.φ z)))
    (quot : translationQuotient π₀ U B.subgroup)

variable {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
    (projection : J → (Y ⟶ C)) [∀ i, IsMonHom (projection i)]
    (coords : ∀ (z : J → Points k) i, U (.ofAdd z) ≫ projection i = c (.ofAdd (z i)))


open OddCohomology
variable [IsCommMonObj A] [AlgebraicGeometry.IsReduced A.left]
    [Fintype J] [DecidableEq J]
    [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {H : Type} [AddCommGroup H] {E : H → A.left.Modules}
    {invC : H →+ H} {δ : H → (X →+ H)}
    (reps : PicardRepresentatives u E invC δ)
    (embed : q.Dual →+ H)
    (classes : ∀ β, ∃ V : PicardValues (X := A) (E (embed β)) H,
      ∀ f : A ⟶ A, Nonempty ((Scheme.Modules.pullback f.left).obj (E (embed β)) ≅ E (V.value f)))
    {N : Type} [AddCommGroup N] [IsAddTorsionFree N]
    (polar : H →+ N) (negate : ∀ b, polar b = 0 → invC b = -b)

include reps onPts quot coords classes negate in
theorem comparison_on_product (P : Points k → C.left.Modules)
    (formula : curveValues c P)
    (pull : ∀ i x, Nonempty ((Scheme.Modules.pullback π₀.left).obj
      (E (embed (q.dualCoordinate i x))) ≅ (Scheme.Modules.pullback (projection i).left).obj
        (P (q.isogeny.degree • x)))) :
    q.CurveComparison u (fun β => E (embed β)) := by
  obtain ⟨g,hg,e,ptg⟩ := q.geometric_return π₀ U u onPts quot
  have comp := quotient_second π₀ g e (points_surjective π₀ U u q.φ onPts q.onto)
  refine ⟨C,inferInstance,c,P,formula,fun i => ⟨g ≫ projection i,inferInstance,?_,?_⟩⟩
  · intro x
    rw [← Category.assoc,ptg,coords]
  · let label := embed.comp (q.dualCoordinate i)
    apply coordinate_descent π₀ g (projection i) label P reps.faithful _
      (fun x => classes (q.dualCoordinate i x)) comp (HamiltonCurve.divide_odd q.isogeny.odd)
      (pull i)
    intro x
    have eq : polar (label x) = 0 := by
      obtain ⟨n,odd,kill⟩ := point_odd x
      apply nsmul_right_injective odd.pos.ne'
      change n • polar (label x) = n • (0 : N)
      rw [← map_nsmul,← map_nsmul,kill,map_zero,map_zero,smul_zero]
    have t := reps.inverse (label x)
    rwa [negate _ eq] at t

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
