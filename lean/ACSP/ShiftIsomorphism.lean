import ACSP.GroupProductTranslation
import ACSP.FirstSpaceMultiplier

/-! # Base change of a single translation isomorphism -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstSpace
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (C : FirstSpace k) [GrpObj C.overSpace] (a : A →ₐ[k] k) (b : B →ₐ[k] k)
    (h : affineAcyclic (C.scalarLine A)) (l : affineAcyclic (C.scalarLine B))
open Scheme.Modules
set_option maxHeartbeats 2600000
variable (x : base k A ⟶ C.overSpace)

abbrev ShiftIso :=
  (pullback (C.shift a h x).left).obj (C.scalarLine A) ≅ C.scalarLine A

variable (t : C.ShiftIso a h x)

def shiftMap (t : C.ShiftIso a h x) : Map (C.overAlgebra a h) (C.overAlgebra a h) :=
  ⟨(C.shift a h x).left,Over.w _,alongSection t⟩

theorem shiftMap_iso : IsIso (C.shiftMap a h x t).lift := by
  have := C.shift_iso a h x
  exact LiftSquare.along_isIso t

theorem shiftMap_over :
    (C.shiftMap a h x t).overRing (C.fromScalars a h) (C.fromScalars a h) (AlgHom.id k A) := by
  intro z
  have eq : (C.shift a h x).left ≫ (C.fromScalars a h).projection.left =
      (C.fromScalars a h).projection.left :=
    congrArg (fun f : (C.overAlgebra a h).overSpace ⟶ base k A => f.left) (C.shift_second a h x)
  rw [C.second_projection] at eq
  have e := congrArg Scheme.Hom.appTop eq
  erw [Scheme.Hom.comp_appTop] at e
  exact congrArg (fun f => (f : Γ((base k A).left,⊤) ⟶ Γ((C.overAlgebra a h).X,⊤)).hom
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom z)) e

variable (i : A →ₐ[k] B)

theorem shift_square :
    (C.alongMap a b h l i).f ≫ (C.shift a h x).left =
      (C.shift b l (change i ≫ x)).left ≫ (C.alongMap a b h l i).f :=
  congrArg (fun f : (C.overAlgebra b l).overSpace ⟶ (C.overAlgebra a h).overSpace =>
    f.left) (C.shift_natural a b h l i x)

def shiftExtension (t : C.ShiftIso a h x) : C.ShiftIso b l (change i ≫ x) :=
  let v := (C.shift b l (change i ≫ x)).left
  let u := (C.alongMap a b h l i).f
  let p := compositePull C.L (C.along_fst i)
  (pullback v).mapIso p.symm ≪≫
    compositePull (C.scalarLine A) (rfl : v ≫ u = v ≫ u) ≪≫
    compositeIso (C.shift_square a b h l x i) t p

omit [GrpObj C.overSpace] in
theorem recover_composite {X Y : Scheme.{0}} {f : Y ⟶ X} {g : Y ⟶ Y}
    {L : X.Modules} {N : Y.Modules} (p : (pullback f).obj L ≅ N)
    (t : (pullback (g ≫ f)).obj L ≅ N) :
    compositeIso (rfl : g ≫ f = g ≫ f) p
      ((pullback g).mapIso p.symm ≪≫ compositePull L (rfl : g ≫ f = g ≫ f) ≪≫ t) = t := by
  ext1
  simp [compositeIso]

theorem shiftMap_square :
    Map.square (C.shiftMap a h x t) (C.alongMap a b h l i) (C.alongMap a b h l i)
      (C.shiftMap b l (change i ≫ x) (C.shiftExtension a b h l x i t)) := by
  let v := (C.shift b l (change i ≫ x)).left
  let u := (C.alongMap a b h l i).f
  let p := compositePull C.L (C.along_fst i)
  let d := C.shiftExtension a b h l x i t
  let e := C.shift_square a b h l x i
  have agree : compositeIso (rfl : v ≫ u = v ≫ u) p d = compositeIso e t p := by
    exact recover_composite (g := v) p (compositeIso e t p)
  refine ⟨e,?_⟩
  exact (composite_along e t p).trans ((congrArg alongSection agree.symm).trans
    (composite_along (rfl : v ≫ u = v ≫ u) p d).symm)

end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace
