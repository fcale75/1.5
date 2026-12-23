import ACSP.EulerExtendFunctions

namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech LocalFrameMap
open Module PicardSystem
noncomputable section
set_option maxHeartbeats 3000000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem Y.left B) (f : X ⟶ Y)

open MonObj FiniteDegree
open scoped Classical
variable [IsAlgClosed k] [GrpObj X] [GrpObj Y] [IsProper X.hom] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    [IsFinite f.left] [Etale f.left] [Surjective f.left]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

theorem ample_bounds (cx : lineFinite X) (cy : lineFinite Y) (h : B) (amp : ample (Q.rep h)) :
    ∃ j : ℕ, 0 < j ∧
      sectionBounds P Q (Q.pullClass P f.left (j • h)) (j • h) (degree f.left) := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have := finiteDeck f
  let _ := Fintype.ofFinite (deckSubgroup f)
  let x := origin (1 : pt ⟶ X).left
  obtain ⟨j,pos,U,mem,aff,cut⟩ := (ample_iff Q h).mp amp (f.left x)
  have ne : (f.left ⁻¹ᵁ U : Set X.left).Nonempty := ⟨x,mem⟩
  obtain ⟨b,det⟩ := orbit_matrix f aff mem
  obtain ⟨r,e,he,ext⟩ := extend_functions f.left Q _ cut ne b
  refine ⟨j,pos,?_⟩
  rw [← deck_degree f,Nat.card_eq_fintype_card]
  exact bounds_of_extension P Q f cx cy (coverTranslations f (Rigidity.fibres f))
    _ cut ne b det r he ext

end
end ACSP.Polarization.Euler
