import ACSP.KernelCoverSquare

namespace ACSP.Inversion.KernelCoordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel ProjectivePair.Cech.LocalFrameMap
noncomputable section
variable {k : Type} [Field k]
    {X Y U V : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    {a : U ⟶ X} {f : U ⟶ V} {b : V ⟶ Y} (sq : IsPullback a f φ b)
set_option maxHeartbeats 2500000

open Scheme.Modules

/-- An isomorphism on a base change of an isogeny descends uniquely as soon
as it is unchanged by the universal translation in the kernel. -/
theorem descend_invariant [IsFinite φ.left] [Flat φ.left] [Surjective φ.left]
    {M N : V.left.Modules} (freeN : locallyFreeOne N) (freeM : locallyFreeOne M)
    (i : (Scheme.Modules.pullback f.left).obj N ≅ (Scheme.Modules.pullback f.left).obj M)
    (eq : restrictIso (rfl : (prod.fst : U ⨯ base k D.R ⟶ U).left ≫ f.left =
        (prod.fst : U ⨯ base k D.R ⟶ U).left ≫ f.left) i =
      restrictIso (D.kernelAction_scheme sq).w.symm i) :
    ∃! j : N ≅ M, (Scheme.Modules.pullback f.left).mapIso j = i := by
  have h : IsPullback a.left f.left φ.left b.left := sq.map (Over.forget _)
  have : IsFinite f.left := MorphismProperty.of_isPullback h inferInstance
  have : Flat f.left := MorphismProperty.of_isPullback h inferInstance
  have : Surjective f.left := MorphismProperty.of_isPullback h inferInstance
  exact flat_descend_iso (D.kernelAction_scheme sq) freeN freeM i eq

end
end ACSP.Inversion.KernelCoordinates
