import SymmetricLaws
import ACSP.AmpleCubicData

/-! # Localizing the two geometric inputs to one cubic

Only varieties with a finite étale surjection from a power of the cubic
are used. The morphism need not take the identity to the identity.
-/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
set_option maxHeartbeats 1900000
variable {k : Type} [Field k]
local notation "Var" => Over (Spec (CommRingCat.of k))

def coveredByPower (E Z : Var) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (Y : Var) (p : J → (Y ⟶ E)),
    Nonempty (IsLimit (Fan.mk (f := fun _ : J => E) Y p)) ∧
    ∃ f : Y ⟶ Z, IsFinite f.left ∧ Etale f.left ∧ Surjective f.left

variable [CharP k 2] [IsAlgClosed k]

def lawsOnPowers (E : Var) : Prop :=
  ∀ (Z : Var) [GrpObj Z] [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left],
    coveredByPower E Z → HasAmple Z → Snapper.SymmetricLaws Z

theorem lawsOnPowers.onProduct {E Y : Var} (r : lawsOnPowers E) {J : Type} [Fintype J]
    (p : J → (Y ⟶ E)) (prod : IsLimit (Fan.mk (f := fun _ : J => E) Y p)) :
    AmpleOn Y where
  dual := PicardDual.hasDual_proved
  here := by
    intro _ _ _ amp
    have : IsFinite (Over.Hom.left (𝟙 Y)) := by rw [Over.id_left]; infer_instance
    have : Etale (Over.Hom.left (𝟙 Y)) := by rw [Over.id_left]; infer_instance
    have : Surjective (Over.Hom.left (𝟙 Y)) := by rw [Over.id_left]; infer_instance
    exact (r Y ⟨J,inferInstance,Y,p,⟨prod⟩,𝟙 Y,inferInstance,inferInstance,inferInstance⟩ amp).ample
  laws := by
    intro _ _ _ _ _ _ _ _ _ _ _ Z _ _ _ f fin et sur amp
    exact (r Z ⟨J,inferInstance,Y,p,⟨prod⟩,f,fin,et,sur⟩ amp).ample

theorem lawsOnPowers.toInputs {E : Var} [GrpObj E] (r : lawsOnPowers E) :
    AmpleOnPowers E where
  power := by
    intro J _ _ Y _ _ _ p _ prod
    exact r.onProduct p prod
  curve := by
    apply r.onProduct (fun _ : Unit => 𝟙 E)
    refine Fan.IsLimit.mk _ (fun s => s.proj ()) ?_ ?_
    · intro s j
      exact Category.comp_id _
    · intro s m hm
      simpa using hm ()

end
end ACSP.Polarization
#print axioms ACSP.Polarization.lawsOnPowers.toInputs
