import ACSP.RestrictedSymmetricSquare
import ACSP.LineTensorTransport

/-! # Transport the tensor square to a chosen representative -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap OddCohomology
noncomputable section
set_option maxHeartbeats 2400000


variable {k G H : Type} [Field k] [AddCommGroup G] [AddCommGroup H]
    {X Z : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Z]
    {u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)}
    {E : H → Z.left.Modules} {invC : H →+ H} {δ : H → (G →+ H)}
    (D : PicardRepresentatives u E invC δ) (a : H) (j : X ⟶ Z) [IsMonHom j]


include D in
theorem PicardRepresentatives.square_iso (symm : invC a = a) {M : X.left.Modules}
    (i : M ≅ (Scheme.Modules.pullback j.left).obj (E (a+a))) :
    let L := (Scheme.Modules.pullback j.left).obj (E a)
    Nonempty (TensorSquare L M) ∧ ∃ α : L ⟶ (Scheme.Modules.pushforward (inverseMap X)).obj L,
      IsIso α := by
  intro L
  have line : locallyFreeOne L := by
    intro x
    obtain ⟨U,h,e,t⟩ := D.line a (j.left x)
    exact ⟨j.left ⁻¹ᵁ U,h,_,inverseImage_frame j.left t⟩
  exact ⟨⟨((D.add j.left a a).some.transport (Iso.refl _) (Iso.refl _) i.symm).squareOn line⟩,
    (D.restricted_square a j symm).2⟩

end
end ACSP.Inversion.ProjectivePair.Cech
