import PowerCovers
import QuotientIndex
import TraceDescent
import OneValue
import ImageRR

/-! # Index on powers only

Both laws are now needed only on products of the cubic itself.
The corresponding assertions on finite étale images are proved below.
-/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
open Inversion HamiltonCurve ProjectivePair.Cech LocalFrameMap PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
local notation "Var" => Over (Spec (CommRingCat.of k))

def isPower (E Y : Var) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : J → (Y ⟶ E)),
    Nonempty (IsLimit (Fan.mk (f := fun _ : J => E) Y p))

structure PowerLaws (E : Var) : Prop where
  index : ∀ (Y : Var) [GrpObj Y] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left],
    isPower E Y → HasAmple Y → Snapper.SymmetricIndex Y
  rr : ∀ (Z : Var) [GrpObj Z] [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left],
    coveredByPower E Z → HasAmple Z → Snapper.SymmetricRR Z

theorem lawsOnPowers.powerLaws {E : Var} (r : lawsOnPowers E) : PowerLaws E where
  index := by
    intro Y _ _ _ pow amp
    obtain ⟨J,_,p,⟨prod⟩⟩ := pow
    have : IsFinite (Over.Hom.left (𝟙 Y)) := by rw [Over.id_left]; infer_instance
    have : Etale (Over.Hom.left (𝟙 Y)) := by rw [Over.id_left]; infer_instance
    have : Surjective (Over.Hom.left (𝟙 Y)) := by rw [Over.id_left]; infer_instance
    exact (r Y ⟨J,inferInstance,Y,p,⟨prod⟩,𝟙 Y,inferInstance,inferInstance,inferInstance⟩ amp).indexLaw
  rr := by
    intro Z _ _ _ cov amp
    exact (r Z cov amp).rrLaw

/-- No hypothesis on a quotient, even for one polarization. -/
structure ProductLaws (E : Var) : Prop where
  power : ∀ (Y : Var) [GrpObj Y] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left],
    isPower E Y → HasAmple Y → Snapper.SymmetricLaws Y

/-- The two geometric laws on the powers and one normalization on each image. -/
structure NormalizedPowers (E : Var) : Prop where
  power : ∀ (Y : Var) [GrpObj Y] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left],
    isPower E Y → HasAmple Y → Snapper.SymmetricLaws Y
  image : ∀ (Z : Var) [GrpObj Z] [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left],
    coveredByPower E Z → HasAmple Z →
    ∀ {B : Type} [AddCommGroup B] (Q : PicardSystem Z.left B) (T : PicardProducts Z)
      (F : DualVariety Q T), oneValue F

theorem PowerLaws.normalized {E : Var} (r : PowerLaws E) : NormalizedPowers E where
  power := by
    intro Y _ _ _ pow amp
    refine ⟨r.index Y pow amp,?_⟩
    obtain ⟨J,_,p,⟨prod⟩⟩ := pow
    have : IsFinite (Over.Hom.left (𝟙 Y)) := by rw [Over.id_left]; infer_instance
    have : Etale (Over.Hom.left (𝟙 Y)) := by rw [Over.id_left]; infer_instance
    have : Surjective (Over.Hom.left (𝟙 Y)) := by rw [Over.id_left]; infer_instance
    exact r.rr Y ⟨J,inferInstance,Y,p,⟨prod⟩,𝟙 Y,inferInstance,inferInstance,inferInstance⟩ amp
  image := by
    intro Z _ _ _ cov amp _ _ Q T F
    exact oneValue_of_ample F amp ((r.rr Z cov amp).ample F)

variable {E Y : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Y]
theorem ProductLaws.onProduct (r : ProductLaws E)
    (u : Multiplicative (HamiltonCurve.Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    {J : Type} [Fintype J]
    (p : J → (Y ⟶ E)) [∀ j, IsMonHom (p j)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) Y p)) :
    AmpleOn Y where
  dual := PicardDual.hasDual_proved
  here := by
    intro _ _ _ amp
    exact (r.power Y ⟨J,inferInstance,p,⟨prod⟩⟩ amp).ample
  laws := by
    have degrees : ∀ [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
        {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z] [IsProper Z.hom]
        [AlgebraicGeometry.IsIntegral Z.left] (f : Y ⟶ Z) [IsFinite f.left] [Etale f.left]
        [Surjective f.left], Odd (degree f.left) := by
      intro _ _ Z _ _ _ f _ _ _
      exact odd_power_cover (labels u p prod) f
    intro _ _ _ A _ P S cx a pr sym Z _ _ _ f fin et sur amp
    have odd := degrees f
    obtain ⟨D⟩ := PicardDual.hasDual_proved P S
    have rr {B : Type} [AddCommGroup B] (Q : PicardSystem Z.left B) (T : PicardProducts Z)
        (F : DualVariety Q T) : Snapper.ampleRR F :=
      fun b _ => rr_on_image D F cx f odd amp a pr sym b
    constructor
    · intro B _ Q h am b q hq nz i ne
      have := PrimeProduct.commutes Z 2
      obtain ⟨_,_,_,⟨T⟩⟩ := LineHom.picardGroupFunctor.varieties (poincare_proved k) Z
      obtain ⟨F⟩ := PicardDual.hasDual_proved Q T
      exact quotient_index_vanishing D F cx (rr Q T F) f (trace_descent f odd P Q)
        a pr sym h am b q hq nz i ne
    · intro B _ Q T F
      exact rr Q T F

theorem ProductLaws.toInputs (r : ProductLaws E)
    (u : Multiplicative (HamiltonCurve.Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)) : AmpleOnPowers E where
  power := by
    intro J _ _ Y _ _ _ p _ prod
    exact r.onProduct u p prod
  curve := by
    apply r.onProduct u (fun _ : Unit => 𝟙 E)
    refine Fan.IsLimit.mk _ (fun s => s.proj ()) ?_ ?_
    · intro s j
      exact Category.comp_id _
    · intro s m hm
      simpa using hm ()

theorem NormalizedPowers.toInputs (r : NormalizedPowers E)
    (u : Multiplicative (HamiltonCurve.Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)) : AmpleOnPowers E :=
  ProductLaws.toInputs ⟨r.power⟩ u

theorem PowerLaws.toInputs (r : PowerLaws E)
    (u : Multiplicative (HamiltonCurve.Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)) :
    AmpleOnPowers E := r.normalized.toInputs u

end
end ACSP.Polarization
#print axioms ACSP.Polarization.ProductLaws.toInputs
#print axioms ACSP.Polarization.NormalizedPowers.toInputs
#print axioms ACSP.Polarization.PowerLaws.toInputs
