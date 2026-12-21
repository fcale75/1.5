import ACSP.CoordinatePullClass
import ACSP.CoordinatePolarEntry
import ACSP.GeometricReturn
import ACSP.DeckCurvePullback

/-! # The coordinate bundles from polarization and translation -/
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


open Index Matrix Hermitian.QuaternionModel.Hamilton OddCohomology
open scoped Matrix Quaternion
variable [Fintype J] [DecidableEq J] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    (w : Omega k) {H P K J' : Type} [AddCommGroup H] [AddCommGroup P] [AddCommGroup K]
    [DecidableEq J'] (e : J' ≃ J) (hom : H →+ q.HomDual w)
    (pull : H →+ P) (polar : P →+ Matrix J' J' Rational)
    (natural : ∀ b, let g := factorColumns e B.index
      polar (pull b) = gᴴ * (q.dualMaps w).matrix (hom b) * g)
    {E : H → A.left.Modules} {invA : H →+ H} (embed : q.Dual →+ H)
    (repA : PicardRepresentatives u E invA
      (fun b => embed.comp ((q.dualMaps w).ev (hom b))))
    {L : P → Y.left.Modules}
    (classes : ∀ b, (Scheme.Modules.pullback π₀.left).obj (E b) ≅ L (pull b))
    (faithful : ∀ x y, Nonempty (L x ≅ L y) → x = y)
    {R : K → C.left.Modules} {invC : K →+ K} {η₀ : K → (Points k →+ K)}
    (repC : PicardRepresentatives c R invC η₀)
    (a : K) (incl : J → (K →+ P))
    (projClass : ∀ i t, Nonempty ((Scheme.Modules.pullback (projection i).left).obj
      (R t) ≅ L (incl i t)))
    (axis : ∀ i, polar (incl i a) = single (e.symm i) (e.symm i) 1)
    (represent : ∀ r : A ⟶ C, IsMonHom r →
      ∃ b, Nonempty ((Scheme.Modules.pullback r.left).obj (R a) ≅ E b))

include natural onPts quot coords repA repC classes faithful projClass axis represent in
theorem comparison_of_polar
    (power : Nonempty ((Scheme.Modules.pullback ((𝟙 C)^q.isogeny.degree).left).obj (R a)
      ≅ R (q.isogeny.degree^2 • a)))
    (formula : curveValues c (fun x => R (η₀ a x))) :
    q.CurveComparison u (fun β => E (embed β)) := by
  obtain ⟨r,hr,eq,pt⟩ := q.geometric_coordinates π₀ U u onPts quot c projection coords
  refine ⟨C,inferInstance,c,_,formula,fun i => ⟨r i,hr i,pt i,?_⟩⟩
  obtain ⟨b,⟨iso⟩⟩ := represent (r i) (hr i)
  have up := coordinate_pull_class π₀ (r i) (projection i) pull (incl i) classes
    (projClass i) faithful (eq i) iso power
  have he := q.entry_of_projection w e hom pull polar natural i up (axis i)
  intro x
  obtain ⟨z,hz⟩ := q.return_coordinate_onto i x
  have hz' := pt i z
  rw [hz] at hz'
  have t := difference_class repA repC (r i) iso hz'
  change Nonempty (_ ≅ E (embed ((q.dualMaps w).ev (hom b) z))) at t
  rw [he] at t
  change Nonempty (_ ≅ E (embed (q.dualCoordinate i (q.isogeny.toPower z i)))) at t
  rwa [hz] at t

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
