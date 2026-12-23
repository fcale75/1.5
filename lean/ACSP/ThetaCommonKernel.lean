import ACSP.ThetaOddQuotient

namespace ACSP.Inversion.KernelCoordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ProjectivePair.Cech ACSP.TwoLines.FiniteKernel
noncomputable section
set_option maxHeartbeats 2700000
variable {k : Type} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] [GrpObj Z] {φ : X ⟶ Y} {ψ : X ⟶ Z}
    {L : X.left.Modules} (D : KernelCoordinates φ)
    (h : translationKernel L φ) (h' : translationKernel L ψ)

include h h' in
theorem same_kernel {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ X) :
    x ≫ φ = 1 ↔ x ≫ ψ = 1 := by
  obtain ⟨A,ag,⟨P⟩⟩ := LineHom.picardGroupFunctor.classes T.left
  obtain ⟨B,bg,⟨Q⟩⟩ := LineHom.picardGroupFunctor.classes (X ⨯ T).left
  exact (h P Q x).trans (h' P Q x).symm

def commonMap (h : translationKernel L φ) (h' : translationKernel L ψ) :
    equalizer φ (1 : X ⟶ Y) ⟶ equalizer ψ (1 : X ⟶ Z) :=
  equalizer.lift (equalizer.ι φ 1) (by
    rw [comp_one,← same_kernel h h',equalizer.condition,comp_one])

def commonIso (h : translationKernel L φ) (h' : translationKernel L ψ) :
    equalizer φ (1 : X ⟶ Y) ≅ equalizer ψ (1 : X ⟶ Z) where
  hom := commonMap h h'
  inv := commonMap h' h
  hom_inv_id := by
    apply (cancel_mono (equalizer.ι φ 1)).mp
    simp [commonMap]
  inv_hom_id := by
    apply (cancel_mono (equalizer.ι ψ 1)).mp
    simp [commonMap]

/-- Keep the coordinate algebra and replace only its identification
with a kernel, using equality of the stabilizer functors. -/
def retarget (h : translationKernel L φ) (h' : translationKernel L ψ) :
    KernelCoordinates ψ where
  R := D.R
  original := D.original ≪≫ commonIso h h'

theorem retarget_inclusion :
    (D.retarget h h').inclusionMap = D.inclusionMap := by
  change (D.original.hom ≫ commonMap h h') ≫ equalizer.ι ψ 1 = D.original.hom ≫ equalizer.ι φ 1
  exact (Category.assoc _ _ _).trans
    (congrArg (fun g => D.original.hom ≫ g)
      (show commonMap h h' ≫ equalizer.ι ψ 1 = equalizer.ι φ 1 from
        equalizer.lift_ι (equalizer.ι φ 1)
          (by rw [comp_one,← same_kernel h h',equalizer.condition,comp_one])))

end
end ACSP.Inversion.KernelCoordinates
