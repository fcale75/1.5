import ACSP.OddPicardRestriction
import ACSP.ThetaSquareScalars

/-! # Restriction of the symmetric square root to a group subscheme -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap OddCohomology
noncomputable section
set_option maxHeartbeats 2400000

def TensorPairing.squareOn {X : Scheme.{0}} {L M : X.Modules}
    (T : TensorPairing L L M) (line : locallyFreeOne L) : TensorSquare L M where
  mul := T.mul
  res h x y := (T.natural h x y).symm
  frames := by
    intro x
    obtain ⟨U,h,t,ht⟩ := line x
    refine ⟨U,h,t,?_⟩
    intro V a
    let y := LocalFrameMap.res L a t
    let g : Γ(L,V) →ₗ[Γ(X,V)] Γ(M,V) := (T.atFrame ht).map V a
    have eq : (fun c : Γ(X,V) => c • T.mul V y y) =
        g ∘ (fun c : Γ(X,V) => c • y) := funext fun c => (map_smul g c y).symm
    refine ⟨ht V a,?_⟩
    change Function.Bijective (fun c : Γ(X,V) => c • T.mul V y y)
    rw [eq]
    exact ((T.atFrame ht).bij V a).comp (ht V a)

variable {k G H : Type} [Field k] [AddCommGroup G] [AddCommGroup H]
    {X Z : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Z]
    {u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)}
    {E : H → Z.left.Modules} {invC : H →+ H} {δ : H → (G →+ H)}
    (D : PicardRepresentatives u E invC δ) (a : H) (j : X ⟶ Z) [IsMonHom j]

include D in
theorem PicardRepresentatives.restricted_square (symm : invC a = a) :
    let L := (Scheme.Modules.pullback j.left).obj (E a)
    let M := (Scheme.Modules.pullback j.left).obj (E (a + a))
    Nonempty (TensorSquare L M) ∧ ∃ α : L ⟶ (Scheme.Modules.pushforward (inverseMap X)).obj L,
      IsIso α := by
  intro L M
  have line : locallyFreeOne L := by
    intro x
    obtain ⟨U,h,e,t⟩ := D.line a (j.left x)
    exact ⟨j.left ⁻¹ᵁ U,h,_,inverseImage_frame j.left t⟩
  refine ⟨⟨(D.add j.left a a).some.squareOn line⟩,?_⟩
  have comm : (𝟙 X)⁻¹ ≫ j = j ≫ (𝟙 Z)⁻¹ := by
    rw [GrpObj.inv_comp,GrpObj.comp_inv,Category.id_comp,Category.comp_id]
  obtain ⟨h⟩ := D.inverse a
  rw [symm] at h
  let w : (Scheme.Modules.pullback (inverseMap X)).obj L ≅ L :=
    compositePull (E a) (g := inverseMap X) (f := j.left)
      (congrArg Over.Hom.left comm) ≪≫
    (compositePull (E a) (g := j.left) (f := inverseMap Z) rfl).symm ≪≫
    (Scheme.Modules.pullback j.left).mapIso h
  have : IsIso (inverseMap X) := ⟨inverseMap X,inverseMap_twice X,inverseMap_twice X⟩
  exact ⟨alongSection w,LiftSquare.along_isIso w⟩

end
end ACSP.Inversion.ProjectivePair.Cech
