import ACSP.DescendGroupLaw
import ACSP.DualReturnPair

/-! # Realizing the return isogeny on the quotient scheme -/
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

include onPts quot in
theorem geometric_return : ∃ g : A ⟶ Y, IsMonHom g ∧
    π₀ ≫ g = (𝟙 Y)^q.isogeny.degree ∧
    ∀ x : X, u (.ofAdd x) ≫ g = U (.ofAdd (q.isogeny.toPower x)) := by
  have : Surjective π₀.left := proper_surjective π₀ (points_surjective π₀ U u q.φ onPts q.onto)
  obtain ⟨g,e⟩ := quotient_return π₀ U (n := q.isogeny.degree) quot
    (fun _ h => B.bounds.choose_spec.killed h)
  refine ⟨g,descend_group_law π₀ g (by rw [e]; exact power_hom _),e,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := q.onto x
  rw [← onPts,Category.assoc,e,comp_pow,Category.comp_id,q.return_forward,
    ofAdd_nsmul,map_pow]

variable {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
    (projection : J → (Y ⟶ C)) [∀ i, IsMonHom (projection i)]
    (coords : ∀ (z : J → Points k) i, U (.ofAdd z) ≫ projection i = c (.ofAdd (z i)))

include onPts quot coords in
theorem geometric_coordinates :
    ∃ r : J → (A ⟶ C), (∀ i, IsMonHom (r i)) ∧
      (∀ i, π₀ ≫ r i = ((𝟙 Y)^q.isogeny.degree) ≫ projection i) ∧
      ∀ i (x : X), u (.ofAdd x) ≫ r i = c (.ofAdd (q.isogeny.toPower x i)) := by
  obtain ⟨g,hg,e,ptg⟩ := q.geometric_return π₀ U u onPts quot
  refine ⟨fun i => g ≫ projection i,fun _ => inferInstance,?_,?_⟩
  · intro i
    rw [← Category.assoc,e]
  · intro i x
    rw [← Category.assoc,ptg,coords]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
