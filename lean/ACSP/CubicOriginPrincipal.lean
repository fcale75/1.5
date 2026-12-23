import ACSP.FiniteFibreTest
import ACSP.ClassifyingOriginFibre
import ACSP.OriginAmple
import ACSP.OriginFiniteTest
import ACSP.IntrinsicPolarization

/-! # The origin gives a principal polarization on the cubic -/
namespace ACSP.OriginDivisor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve Polarization
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C] [IsProper C.hom]
    [AlgebraicGeometry.IsIntegral C.left] {A : Type} [AddCommGroup A]
    {c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C)}
    {R : PicardSystem C.left A} (O : OriginClass c R) (T : PicardProducts C)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

attribute [local instance] PicardProducts.c PicardProducts.a Poincare.sep

omit [CharP k 2] [IsAlgClosed k] [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left] in
theorem detects (j : C ⟶ T.universal.parameter)
    (hj : Classifies T.universal.bundle R T.double (translationFamily R T.double O.base) j)
    (x : pt ⟶ C) (e : x ≫ j = (1 : pt ⟶ C) ≫ j) : x = 1 := by
  have h := classifying_fibre R T.double T.universal _ j hj x
  rw [e,translation_fibre] at h
  have t := classifying_fibre R T.double T.universal _ j hj 1
  rw [translation_fibre] at t
  have eq := R.faithful _ _ ⟨h.some.symm ≪≫ t.some⟩
  obtain ⟨w,rfl⟩ := c.surjective x
  have z : w.toAdd = 0 := by
    apply O.separates
    dsimp only
    rw [ofAdd_zero,map_one]
    exact sub_left_inj.mp eq
  exact (congrArg (fun a => c (.ofAdd a)) z).trans (map_one c)

include T in
theorem principal (H : CubicAffine C.hom (fun x => (c (.ofAdd x)).left))
    (charts : curveCharts c R.rep O.base) :
    (Polarization.invariants k).principal (X := C) (R.rep O.base) := by
  have : IsCommMonObj C := PrimeProduct.commutes C 2
  refine (principal_iff R O.base).mpr ⟨ample_origin O T H charts,?_⟩
  apply (kernel_identity R _).mpr
  obtain ⟨j,hj,_⟩ := T.universal.universal R T.double (translationFamily R T.double O.base)
  intro U x hx
  rw [← show toBase U ≫ (1 : pt ⟶ C) = 1 from comp_one _]
  refine test_fibre j 1 (detects O T j hj) ?_ x ?_
  · intro B cr alg fd sub a v hv
    rw [← Category.assoc,comp_one] at hv
    rw [comp_one]
    exact finite_test R O.base a (unique_section O T charts) v
      ((stabilizer_fibre T.universal R T.double O.base j hj v).mpr hv)
  rw [← Category.assoc,comp_one]
  exact (stabilizer_fibre T.universal R T.double O.base j hj x).mp hx

end
end ACSP.OriginDivisor
