import ACSP.ThetaSquareSubgroup
import ACSP.PointImageScalars

/-! # The correspondence detects scalars on the source of the morphism -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {L P : X.Modules} {t u f d : X ⟶ X}
    {a : L ⟶ (pushforward f).obj P} {α : L ⟶ (pushforward t).obj L}
    {β : P ⟶ (pushforward u).obj P}

set_option maxHeartbeats 800000

namespace LiftSquare

theorem along_cancel (i : (pullback f).obj L ≅ P) {Q : X.Modules}
    {x y : P ⟶ Q}
    (h : alongSection i ≫ (pushforward f).map x = alongSection i ≫ (pushforward f).map y) :
    x = y := by
  unfold alongSection at h
  rw [← Adjunction.homEquiv_naturality_right,← Adjunction.homEquiv_naturality_right] at h
  exact (cancel_epi i.hom).mp (((pullbackPushforwardAdjunction f).homEquiv L Q).injective h)

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {z : Spec (CommRingCat.of k) ⟶ X}

theorem scalar_faithful (rat : z ≫ p = 𝟙 _) (free : LocalFrameMap.locallyFreeOne P)
    {c : k} (h : scalarMap p P c = 𝟙 P) : c = 1 := by
  obtain ⟨U,mem,e,gen,_⟩ := line_of_free free (z (IsLocalRing.closedPoint k))
  have eq : scalars p U c = scalars p U 1 := by
    apply gen.1
    change scalars p U c • e = scalars p U 1 • e
    rw [map_one,one_smul]
    exact congrArg (fun b : P ⟶ P => b.app U e) h
  exact (PointImage.scalar_bijective rat mem).1 (congrArg (z.app U) eq)

theorem central (rat : z ≫ p = 𝟙 _) (free : LocalFrameMap.locallyFreeOne P)
    (i : (pullback f).obj L ≅ P) {c : k}
    (h : LiftSquare f (alongSection i) (scalarTheta L p 1) (scalarTheta P p c)) :
    c = 1 := by
  have one : scalarMap p L 1 = 𝟙 L := by
    ext U x
    change scalars p U 1 • x = x
    rw [map_one,one_smul]
  rw [scalarTheta,one,Category.id_comp] at h
  have id := (over_iff (Category.comp_id f) (Category.id_comp f)).mp
    (identity (a := alongSection i))
  have eq := id.symm.trans ((over_iff (Category.comp_id f) (Category.id_comp f)).mp h)
  unfold overComp at eq
  rw [← Category.assoc,← Category.assoc,cancel_mono] at eq
  have e := along_cancel i eq
  rw [scalarTheta] at e
  apply scalar_faithful rat free
  apply (cancel_mono ((pushforwardId X).inv.app P)).mp
  rw [Category.id_comp,e.symm]

end LiftSquare

end
end ACSP.Inversion.ProjectivePair.Cech

