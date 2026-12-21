import ACSP.FirstSpaceFlat

/-! # A finite affine cover pulled back along a projection with a section

The new atlas is used only for Čech cohomology. It needs no symmetry.
We index its nonempty opens by the section of the original index set. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Module
noncomputable section
variable {X Y : Scheme.{0}} {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {f : Y ⟶ X} {L M N : X.Modules} {P : Y.Modules}
    {I : Type} [Fintype I]
set_option maxHeartbeats 1300000

namespace FirstSpace
open scoped Classical
variable (C : FirstSpace k) {π : Y ⟶ C.X} {ι : C.X ⟶ Y}

def inverseChart (π : Y ⟶ C.X) (ι : C.X ⟶ Y) (y : Y) : Y.Opens :=
  if ι (π y) = y then π ⁻¹ᵁ C.D.U (π y) else ⊥

theorem chart_section (h : ι ≫ π = 𝟙 _) (x : C.X) :
    C.inverseChart π ι (ι x) = π ⁻¹ᵁ C.D.U x := by
  have e : π (ι x) = x := by rw [← Scheme.Hom.comp_apply,h]; rfl
  simp [inverseChart,e]

def inverseAtlas [IsAffineHom π] (h : ι ≫ π = 𝟙 _) :
    Atlas Y (𝟙 Y) (ι C.o) where
  U := C.inverseChart π ι
  I := C.D.I.image ι
  origin := Finset.mem_image_of_mem ι C.D.origin
  covers y := by
    obtain ⟨x,hx,mem⟩ := C.D.covers (π y)
    refine ⟨ι x,Finset.mem_image_of_mem ι hx,?_⟩
    rw [C.chart_section h]
    exact mem
  affine y := by
    unfold inverseChart
    split
    · exact (C.D.affine _).preimage π
    exact isAffineOpen_bot _
  stable _ _ := Iff.rfl
  unique y := by
    constructor
    · unfold inverseChart
      split
      · rename_i hy
        intro mem
        have hx : C.o ∈ C.D.U (π y) := by
          change π (ι C.o) ∈ C.D.U (π y) at mem
          rwa [← Scheme.Hom.comp_apply,h] at mem
        exact hy.symm.trans (congrArg ι ((C.D.unique _).mp hx))
      exact fun m => False.elim m
    rintro rfl
    rw [C.chart_section h]
    change π (ι C.o) ∈ C.D.U C.o
    rw [← Scheme.Hom.comp_apply,h]
    exact (C.D.unique _).mpr rfl

end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
