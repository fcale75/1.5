import ACSP.PoincareRepresentability

/-! # From the Picard group functor to representatives on products

The elementary input is the usual Picard group of a scheme and its
contravariant functoriality. See Stacks, Tag 01CR, Lemmas 17.25.3, 5
and 8 and Definition 17.25.9. A tensor product supplies a pairing on
sections, invertible on fixing a frame of the second factor.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory LocalFrameMap
noncomputable section
set_option maxHeartbeats 2000000

structure LineClassGroup (X : Scheme.{0}) where
  A : Type
  [group : AddCommGroup A]
  cl : ∀ L : X.Modules, locallyFreeOne L → A
  onto : ∀ a : A, ∃ (L : X.Modules) (l : locallyFreeOne L), cl L l = a
  iso : ∀ (L M : X.Modules) (l : locallyFreeOne L) (m : locallyFreeOne M),
    cl L l = cl M m ↔ Nonempty (L ≅ M)
  tensor : ∀ (L M : X.Modules) (l : locallyFreeOne L) (m : locallyFreeOne M),
    ∃ (N : X.Modules) (n : locallyFreeOne N),
      cl N n = cl L l + cl M m ∧ Nonempty (TensorPairing L M N)

attribute [local instance] LineClassGroup.group

theorem pullback_line_class {X Y : Scheme.{0}} (f : Y ⟶ X) {L : X.Modules}
    (h : locallyFreeOne L) : locallyFreeOne ((Scheme.Modules.pullback f).obj L) := by
  intro y
  obtain ⟨U,hy,e,t⟩ := h (f y)
  exact ⟨_,hy,_,inverseImage_frame f t⟩

structure PicardFunctor where
  pic : ∀ X : Scheme.{0}, LineClassGroup X
  pull : ∀ {X Y : Scheme.{0}}, (Y ⟶ X) → (pic X).A →+ (pic Y).A
  pull_cl : ∀ {X Y : Scheme.{0}} (f : Y ⟶ X) (L : X.Modules) (l : locallyFreeOne L),
    (pic Y).cl _ (pullback_line_class f l) = pull f ((pic X).cl L l)

theorem PicardFunctor.classes (P : PicardFunctor) (X : Scheme.{0}) : hasLineClasses X := by
  choose R line eq using (P.pic X).onto
  refine ⟨(P.pic X).A,inferInstance,⟨⟨R,line,?_,?_,?_⟩⟩⟩
  · intro L l
    exact ⟨_,((P.pic X).iso L _ l (line ((P.pic X).cl L l))).mp (eq _).symm⟩
  · intro a b h
    exact (eq a).symm.trans ((((P.pic X).iso _ _ (line a) (line b)).mpr h).trans (eq b))
  · intro Y f a b
    obtain ⟨N,n,e,⟨t⟩⟩ := (P.pic Y).tensor _ _
      (pullback_line_class f (line a)) (pullback_line_class f (line b))
    have u := ((P.pic Y).iso N _ n (pullback_line_class f (line (a+b)))).mp (by
      rw [e,P.pull_cl f _ (line a),P.pull_cl f _ (line b),P.pull_cl f _ (line (a+b)),
        eq,eq,eq,map_add])
    exact ⟨t.transport (Iso.refl _) (Iso.refl _) u.some⟩

theorem PicardFunctor.varieties {k : Type} [Field k] (P : PicardFunctor)
    (h : poincareExistence k) : picardVarieties k :=
  h.products P.classes

end
end ACSP.Inversion.ProjectivePair.Cech
