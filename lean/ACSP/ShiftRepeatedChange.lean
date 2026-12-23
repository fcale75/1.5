import ACSP.ShiftSquareCancel

namespace ACSP.Inversion.ProjectivePair.Cech.FirstSpace
open AlgebraicGeometry CategoryTheory ACSP.TwoLines.FiniteKernel
noncomputable section
set_option maxHeartbeats 3300000
variable {k A B R : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]
    (C : FirstSpace k) (a : A →ₐ[k] k) (b : B →ₐ[k] k) (o : R →ₐ[k] k)
    (h : affineAcyclic (C.scalarLine A)) (l : affineAcyclic (C.scalarLine B))
    (w : affineAcyclic (C.scalarLine R))
    (i : A →ₐ[k] B) (j : B →ₐ[k] R) (m : A →ₐ[k] R)

open CategoryTheory.Limits in
theorem along_compose (e : j.comp i = m) :
    Map.composite (C.alongMap a b h l i) (C.alongMap b o l w j) (C.alongMap a o h w m) := by
  apply Map.cancel_triangle (Iso.refl _) rfl (C.along_triangle a b h l i)
    (C.along_triangle b o l w j) (C.along_triangle a o h w m)
  subst m
  change C.alongAlgebra j ≫ C.alongAlgebra i = C.alongAlgebra (j.comp i)
  apply pullback.hom_ext
  · rw [Category.assoc,along_fst,along_fst,along_fst]
  · rw [Category.assoc,along_snd,← Category.assoc,along_snd,along_snd,
      change_comp,Category.assoc]
    rfl

variable [GrpObj C.overSpace] (x : base k A ⟶ C.overSpace) (t : C.ShiftIso a h x)

abbrev shiftAt (m : A →ₐ[k] R) :=
  C.shiftMap o w (change m ≫ x) (C.shiftExtension a o h w x m t)

theorem shiftAt_square (e : j.comp i = m) :
    Map.square (C.shiftAt a b h l x t i) (C.alongMap b o l w j)
      (C.alongMap b o l w j) (C.shiftAt a o h w x t m) := by
  apply Map.cancel_square (compositePull C.L (C.along_fst i)) rfl
    (C.along_compose a b o h l w i j m e)
    (C.shiftMap_square a b h l x t i) (C.shiftMap_square a o h w x t m)
  change (C.alongMap b o l w j).f ≫ (C.shift b l (change i ≫ x)).left =
    (C.shift o w (change m ≫ x)).left ≫ (C.alongMap b o l w j).f
  rw [← e,change_comp,Category.assoc]
  exact C.shift_square b o l w _ j

end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace
