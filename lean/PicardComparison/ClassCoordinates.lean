import PicardEquivalence

/-! # Changing representatives in an arbitrary Picard system -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
attribute [local instance] LineClassGroup.group
set_option maxHeartbeats 1500000
variable {X Y : Scheme.{0}} {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X A) (Q : PicardSystem Y B)
local notation "C" => LineHom.picardGroupFunctor

namespace PicardSystem

def classes (P : PicardSystem X A) : A →+ ((C).pic X).A :=
  AddMonoidHom.mk' (fun a => ((C).pic _).cl _ (P.line a))
    (fun a b => (C).tensor_class _ _ _ (P.product a b))

def asClasses (P : PicardSystem X A) : A ≃+ ((C).pic X).A :=
  AddEquiv.ofBijective P.classes (by
    constructor
    · intro a b h
      exact P.faithful _ _ ((((C).pic X).iso _ _ (P.line a) (P.line b)).mp h)
    · intro a
      obtain ⟨M,l,rfl⟩ := ((C).pic _).onto a
      obtain ⟨b,h⟩ := P.onto _ l
      exact ⟨b,((((C).pic _).iso _ _ l (P.line b)).mpr h).symm⟩)

def readPic (P : PicardSystem X A) : X.Pic ≃+ A :=
  (StalkLines.equivalence (C) X).trans P.asClasses.symm

theorem readPic_eq (p : X.Pic) (a : A) :
    P.readPic p = a ↔ StalkLines.equivalence (C) X p = ((C).pic _).cl _ (P.line a) :=
  P.asClasses.symm_apply_eq

theorem readPic_pull (f : Y ⟶ X) (p : X.Pic) :
    Q.readPic (f.picMap p) = P.pullClass Q f (P.readPic p) := by
  apply (Q.readPic_eq _ _).mpr
  rw [StalkLines.natural, (P.readPic_eq p _).mp rfl, ← (C).pull_cl]
  exact (((C).pic _).iso _ _ _ _).mpr ⟨P.comparison Q f _⟩

end PicardSystem
end
end ACSP.Inversion.ProjectivePair.Cech
#print axioms ACSP.Inversion.ProjectivePair.Cech.PicardSystem.readPic_pull
