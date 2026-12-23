import ACSP.LineAtlasComparison
import Mathlib.Logic.Small.Basic

/-! # The isomorphism classes of all invertible sheaves form a small type

A point-indexed cover and the transition functions suffice to distinguish
isomorphism classes, even when the entire category of modules is large.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineClasses
open LineAtlas

structure Bundle (X : Scheme.{0}) where
  obj : X.Modules
  line : locallyFreeOne obj

def equivalent (X : Scheme.{0}) : Setoid (Bundle X) where
  r A B := Nonempty (A.obj ≅ B.obj)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun e => ⟨e.some.symm⟩, fun e f => ⟨e.some ≪≫ f.some⟩⟩

def Code (X : Scheme.{0}) : Type :=
  Σ W : X → X.Opens, ∀ (i j : X) (U : X.Opens), U ≤ W i → U ≤ W j → Γ(X,U)

def record {W : X → X.Opens} (A : LineAtlas M W) : Code X :=
  ⟨W,fun _ _ _ a b => A.ratio a b⟩

theorem recorded {W Z : X → X.Opens} (A : LineAtlas M W) (B : LineAtlas N Z)
    (h : Covers W) (eq : record A = record B) : Nonempty (M ≅ N) := by
  have e : W = Z := congrArg Sigma.fst eq
  subst Z
  have t := (Sigma.mk.inj eq).2
  have d := eq_of_heq t
  apply iso_of_ratio A B h
  intro i j U a b
  exact congrFun (congrFun (congrFun (congrFun (congrFun d i) j) U) a) b

theorem has_atlas (A : Bundle X) :
    ∃ W : X → X.Opens, Covers W ∧ Nonempty (LineAtlas A.obj W) := by
  obtain ⟨W,h,e,_⟩ := common A.line A.line
  exact ⟨W,h,e⟩

theorem small_classes (X : Scheme.{0}) : Small.{0} (Quotient (equivalent X)) := by
  let q := Quotient (equivalent X)
  choose W cov ex using (fun a : q => has_atlas a.out)
  let c (a : q) := record (ex a).some
  apply small_of_injective (f := c)
  intro a b e
  have h : (equivalent X).r a.out b.out := recorded (ex a).some (ex b).some (cov a) e
  exact a.out_eq.symm.trans ((Quotient.sound h).trans b.out_eq)

attribute [local instance] small_classes

def Class (X : Scheme.{0}) : Type := Shrink.{0} (Quotient (equivalent X))

def cl (A : Bundle X) : Class X :=
  equivShrink (Quotient (equivalent X)) (Quotient.mk _ A)

theorem cl_eq (A B : Bundle X) : cl A = cl B ↔ Nonempty (A.obj ≅ B.obj) := by
  let e := equivShrink.{0} (Quotient (equivalent X))
  exact ⟨fun h => Quotient.exact (e.injective h),
    fun h => congrArg e (Quotient.sound (s := equivalent X) h)⟩

theorem onto (X : Scheme.{0}) : Function.Surjective (cl (X := X)) := by
  intro a
  obtain ⟨b,h⟩ := (equivShrink.{0} (Quotient (equivalent X))).surjective a
  obtain ⟨c,rfl⟩ := Quotient.mk_surjective b
  exact ⟨c,h⟩

end LineClasses
end
end ACSP.Inversion.ProjectivePair.Cech
