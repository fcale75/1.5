import ACSP.PicardFromCube

/-! # The universal property of a Poincaré bundle

A morphism to the parameter scheme gives a family of invertible sheaves
up to tensoring with a line bundle from the base. Pulling back along a
change of base preserves this description. -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap
noncomputable section
variable {k A B C D E : Type} [Field k]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    {X Y Y' Z : Over (Spec (CommRingCat.of k))}
set_option maxHeartbeats 2100000
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

def Classifies (L : (X ⨯ Z).left.Modules) (Q : PicardSystem Y.left B)
    (S : PicardSystem (X ⨯ Y).left C) (a : C) (f : Y ⟶ Z) : Prop :=
  ∃ b : B, Nonempty ((Scheme.Modules.pullback (prod.map (𝟙 X) f).left).obj L ≅
    S.rep (a - Q.pullClass S (prod.snd : X ⨯ Y ⟶ Y).left b))

structure Poincare (X : Over (Spec (CommRingCat.of k))) where
  parameter : Over (Spec (CommRingCat.of k))
  [sep : IsSeparated parameter.hom]
  [lft : LocallyOfFiniteType parameter.hom]
  bundle : (X ⨯ parameter).left.Modules
  line : locallyFreeOne bundle
  universal : ∀ {Y : Over (Spec (CommRingCat.of k))} {B C : Type}
    [AddCommGroup B] [AddCommGroup C] (Q : PicardSystem Y.left B)
    (S : PicardSystem (X ⨯ Y).left C) (a : C), ∃! f, Classifies bundle Q S a f

variable {L : (X ⨯ Z).left.Modules} {Q : PicardSystem Y.left B}
    {S : PicardSystem (X ⨯ Y).left C} {a : C} {f : Y ⟶ Z}

theorem Classifies.change_base (h : Classifies L Q S a f)
    (P : PicardSystem Y'.left D) (R : PicardSystem (X ⨯ Y').left E) (g : Y' ⟶ Y) :
    Classifies L P R (S.pullClass R (prod.map (𝟙 X) g).left a) (g ≫ f) := by
  obtain ⟨b,⟨i⟩⟩ := h
  let j := prod.map (𝟙 X) g
  let m := prod.map (𝟙 X) f
  let p := (prod.snd : X ⨯ Y ⟶ Y)
  let q := (prod.snd : X ⨯ Y' ⟶ Y')
  have eq : j ≫ m = prod.map (𝟙 X) (g ≫ f) := by
    unfold j m
    rw [prod.map_map,Category.id_comp]
  have comm : j ≫ p = q ≫ g := prod.map_snd _ _
  have pb : S.pullClass R j.left (Q.pullClass S p.left b) =
      P.pullClass R q.left (Q.pullClass P g.left b) := by
    rw [← Q.pull_comp S R,← Q.pull_comp P R]
    exact congrArg (fun z => Q.pullClass R z b) (congrArg Over.Hom.left comm)
  refine ⟨Q.pullClass P g.left b,?_⟩
  change Nonempty ((Scheme.Modules.pullback (prod.map (𝟙 X) (g ≫ f)).left).obj L ≅
    R.rep (S.pullClass R j.left a - P.pullClass R q.left (Q.pullClass P g.left b)))
  rw [← eq,← pb,← map_sub]
  exact ⟨(Scheme.Modules.pullbackComp j.left m.left).symm.app L ≪≫
    (Scheme.Modules.pullback j.left).mapIso i ≪≫ S.comparison R j.left _⟩

theorem Classifies.vertical (h : Classifies L Q S a f) (z : Classifies L Q S 0 f) :
    ∃ b : B, a = Q.pullClass S (prod.snd : X ⨯ Y ⟶ Y).left b := by
  obtain ⟨b,⟨i⟩⟩ := h
  obtain ⟨c,⟨j⟩⟩ := z
  have eq := S.faithful _ _ ⟨i.symm ≪≫ j⟩
  refine ⟨b-c,?_⟩
  rw [map_sub]
  exact by rw [sub_eq_iff_eq_add.mp eq]; abel

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
