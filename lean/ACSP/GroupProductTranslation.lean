import ACSP.FirstSpaceChangeAlgebra
import ACSP.FirstSpaceExtend

/-! # Translation by a point of the group over a test algebra -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstSpace
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (C : FirstSpace k) [GrpObj C.overSpace] (a : A →ₐ[k] k) (b : B →ₐ[k] k)
    (h : affineAcyclic (C.scalarLine A)) (l : affineAcyclic (C.scalarLine B))
set_option maxHeartbeats 1600000

def shift (x : base k A ⟶ C.overSpace) : ((C.overAlgebra a h).overSpace) ⟶ ((C.overAlgebra a h).overSpace) :=
  let t := ((C.fromBase a h).underlying) * (((C.fromScalars a h).projection) ≫ x)
  let d := (C.pullback_square a h).lift t.left ((C.fromScalars a h).projection).left ((Over.w t).trans (Over.w ((C.fromScalars a h).projection)).symm)
  Over.homMk d (by
    change d ≫ (C.fromBase a h).f ≫ C.p = _
    rw [← Category.assoc,IsPullback.lift_fst]
    exact Over.w t)

theorem shift_first (x : base k A ⟶ C.overSpace) :
    C.shift a h x ≫ ((C.fromBase a h).underlying) = ((C.fromBase a h).underlying) * (((C.fromScalars a h).projection) ≫ x) := by
  ext1
  exact IsPullback.lift_fst _ _ _ _

theorem shift_second (x : base k A ⟶ C.overSpace) :
    C.shift a h x ≫ ((C.fromScalars a h).projection) = ((C.fromScalars a h).projection) := by
  ext1
  exact IsPullback.lift_snd _ _ _ _

omit [GrpObj C.overSpace] in
theorem shift_ext {T : Over (Spec (CommRingCat.of k))} {f g : T ⟶ ((C.overAlgebra a h).overSpace)}
    (fst : f ≫ ((C.fromBase a h).underlying) = g ≫ ((C.fromBase a h).underlying)) (snd : f ≫ ((C.fromScalars a h).projection) = g ≫ ((C.fromScalars a h).projection)) : f = g := by
  ext1
  apply (C.pullback_square a h).hom_ext
  · exact congrArg (fun z : T ⟶ C.overSpace => z.left) fst
  exact congrArg (fun z : T ⟶ base k A => z.left) snd

theorem shift_mul (x y : base k A ⟶ C.overSpace) :
    C.shift a h x ≫ C.shift a h y = C.shift a h (x*y) := by
  apply C.shift_ext a h
  · rw [Category.assoc,shift_first,comp_mul,shift_first,← Category.assoc _ ((C.fromScalars a h).projection),
      shift_second,shift_first,comp_mul,_root_.mul_assoc]
  rw [Category.assoc,shift_second,shift_second,shift_second]

theorem shift_one : C.shift a h 1 = 𝟙 _ := by
  apply C.shift_ext a h
  · rw [shift_first,comp_one,_root_.mul_one,Category.id_comp]
  rw [shift_second,Category.id_comp]

theorem shift_iso (x : base k A ⟶ C.overSpace) : IsIso (C.shift a h x).left := by
  have : IsIso (C.shift a h x) :=
    ⟨C.shift a h x⁻¹,by rw [shift_mul,mul_inv_cancel,shift_one],
      by rw [shift_mul,inv_mul_cancel,shift_one]⟩
  exact (Over.forget (Spec (CommRingCat.of k))).map_isIso (C.shift a h x)

variable (i : A →ₐ[k] B)

theorem shift_natural (x : base k A ⟶ C.overSpace) :
    ((C.alongMap a b h l i).underlying) ≫ C.shift a h x = C.shift b l (change i ≫ x) ≫ ((C.alongMap a b h l i).underlying) := by
  have fst : ((C.alongMap a b h l i).underlying) ≫ ((C.fromBase a h).underlying) = ((C.fromBase b l).underlying) := by ext1; exact C.along_fst i
  have snd : ((C.alongMap a b h l i).underlying) ≫ ((C.fromScalars a h).projection) = ((C.fromScalars b l).projection) ≫ change i := by
    ext1
    change C.alongAlgebra i ≫ ((C.fromScalars a h).projection).left = ((C.fromScalars b l).projection).left ≫ (change i).left
    rw [second_projection,second_projection]
    exact C.along_snd i
  apply C.shift_ext a h
  · rw [Category.assoc,shift_first,comp_mul,fst,← Category.assoc _ ((C.fromScalars a h).projection),snd,
      Category.assoc,Category.assoc,fst,shift_first]
  rw [Category.assoc,shift_second,snd,Category.assoc,snd,← Category.assoc,shift_second]

end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace
