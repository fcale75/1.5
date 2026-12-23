import ACSP.FiberIsoNaturality

/-! # Evaluation of a translation isomorphism at a variable point -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstSpace
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
open Scheme.Modules
noncomputable section
set_option maxHeartbeats 3100000
variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (C : FirstSpace k) (a : A →ₐ[k] k) (b : B →ₐ[k] k)
    (h : affineAcyclic (C.scalarLine A)) (l : affineAcyclic (C.scalarLine B))
    {T W : Over (Spec (CommRingCat.of k))}
    (z : T ⟶ C.overSpace) (s : T ⟶ base k A)

def parameterPoint : T ⟶ (C.overAlgebra a h).overSpace :=
  let d := (C.pullback_square a h).lift z.left s.left ((Over.w z).trans (Over.w s).symm)
  Over.homMk d (by
    change d ≫ (C.fromBase a h).f ≫ C.p = _
    rw [← Category.assoc,IsPullback.lift_fst]
    exact Over.w z)

theorem parameter_first :
    C.parameterPoint a h z s ≫ (C.fromBase a h).underlying = z := by
  ext1
  exact IsPullback.lift_fst _ _ _ _

theorem parameter_second :
    C.parameterPoint a h z s ≫ (C.fromScalars a h).projection = s := by
  ext1
  exact IsPullback.lift_snd _ _ _ _

theorem parameter_first_left :
    (C.parameterPoint a h z s).left ≫ (C.fromBase a h).f = z.left :=
  congrArg Over.Hom.left (C.parameter_first a h z s)

theorem parameter_natural (u : W ⟶ T) :
    u ≫ C.parameterPoint a h z s = C.parameterPoint a h (u ≫ z) (u ≫ s) := by
  apply C.shift_ext a h
  · rw [Category.assoc,parameter_first,parameter_first]
  rw [Category.assoc,parameter_second,parameter_second]

theorem parameter_along (m : T ⟶ base k B) (i : A →ₐ[k] B) (e : m ≫ change i = s) :
    C.parameterPoint b l z m ≫ (C.alongMap a b h l i).underlying =
      C.parameterPoint a h z s := by
  have fst : (C.alongMap a b h l i).underlying ≫ (C.fromBase a h).underlying =
      (C.fromBase b l).underlying := by ext1; exact C.along_fst i
  have snd : (C.alongMap a b h l i).underlying ≫ (C.fromScalars a h).projection =
      (C.fromScalars b l).projection ≫ change i := by
    ext1
    change (C.alongAlgebra i) ≫ (C.fromScalars a h).projection.left =
      (C.fromScalars b l).projection.left ≫ _
    rw [C.second_projection,C.second_projection]
    exact C.along_snd i
  apply C.shift_ext a h
  · rw [Category.assoc,fst,parameter_first,parameter_first]
  rw [Category.assoc,snd,← Category.assoc,parameter_second,parameter_second,e]

variable [GrpObj C.overSpace] (v : base k A ⟶ C.overSpace) (z' : T ⟶ C.overSpace)

theorem parameter_shift (e : z * (s ≫ v) = z') :
    C.parameterPoint a h z s ≫ C.shift a h v = C.parameterPoint a h z' s := by
  apply C.shift_ext a h
  · rw [Category.assoc,shift_first,comp_mul,parameter_first,← Category.assoc,parameter_second,
      parameter_first,e]
  rw [Category.assoc,shift_second,parameter_second,parameter_second]

end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace
