import ACSP.PicardGroupClasses
import ACSP.TranslationStabilizer

/-! # The stabilizer on arbitrary parameter schemes

A family of translates has the original class precisely when it is
the original line bundle tensored by an invertible sheaf from the base.
No restriction to field-valued points or reduced bases is made here.
-/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ProjectivePair.Cech ProjectivePair.Cech.LocalFrameMap
noncomputable section
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {L : X.left.Modules} {φ : X ⟶ Y}
set_option maxHeartbeats 2200000

def stabilizesUpToTwist (L : X.left.Modules) (φ : X ⟶ Y) : Prop :=
  ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ X),
    let p := (prod.fst : X ⨯ T ⟶ X)
    let q := (prod.snd : X ⨯ T ⟶ T)
    x ≫ φ = 1 ↔ ∃ N : T.left.Modules, locallyFreeOne N ∧ Nonempty
      (TensorPairing ((Scheme.Modules.pullback p.left).obj L)
        ((Scheme.Modules.pullback q.left).obj N)
        ((Scheme.Modules.pullback (p * (q ≫ x)).left).obj L))

theorem translationKernel.twist (h : translationKernel L φ)
    (line : locallyFreeOne L) (P : PicardFunctor) : stabilizesUpToTwist L φ := by
  intro T x p q
  obtain ⟨D,d,⟨U⟩⟩ := P.classes T.left
  obtain ⟨E,e,⟨V⟩⟩ := P.classes (X ⨯ T).left
  constructor
  · intro eq
    obtain ⟨b,a,⟨i⟩,⟨j⟩⟩ := (h U V x).mp eq
    let t := V.product b (U.pullClass V q.left a)
    exact ⟨U.rep a,U.line a,⟨t.transport i (U.comparison V q.left a) j.symm⟩⟩
  · rintro ⟨N,n,⟨t⟩⟩
    obtain ⟨a,⟨i⟩⟩ := U.onto N n
    obtain ⟨b,⟨j⟩⟩ := V.onto _ (pullback_line_class p.left line)
    obtain ⟨c,⟨l⟩⟩ := V.onto _ (pullback_line_class (p * (q ≫ x)).left line)
    let u := (Scheme.Modules.pullback q.left).mapIso i ≪≫ U.comparison V q.left a
    have eq : b + U.pullClass V q.left a = c := V.sum_of_pairing (t.transport j.symm u.symm l)
    apply (h U V x).mpr
    refine ⟨b,a,⟨j⟩,?_⟩
    change Nonempty (_ ≅ V.rep (b + U.pullClass V q.left a))
    rw [eq]
    exact ⟨l⟩

end
end ACSP.Inversion
