import ACSP.ShiftFiberPoint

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

variable [GrpObj C.overSpace] (v : base k A ⟶ C.overSpace)
    (t : C.ShiftIso a h v) (z' : T ⟶ C.overSpace) (e : z * (s ≫ v) = z')

theorem parameter_shift_left (e : z * (s ≫ v) = z') :
    (C.parameterPoint a h z s).left ≫ (C.shift a h v).left =
      (C.parameterPoint a h z' s).left :=
  congrArg Over.Hom.left (C.parameter_shift a h z s v z' e)

/-- The lift gives L(z+v) ≅ L(z) for an arbitrary family of points. -/
def onFiber (e : z * (s ≫ v) = z') :
    (pullback z'.left).obj C.L ≅ (pullback z.left).obj C.L :=
  Fiber.transport (C.parameter_first_left a h z' s) (C.parameter_first_left a h z s)
    (C.parameter_shift_left a h z s v z' e) t

theorem onFiber_natural (u : W ⟶ T) (w w' : W ⟶ C.overSpace) (m : W ⟶ base k A)
    (e : z * (s ≫ v) = z') (d : w * (m ≫ v) = w')
    (hw : u ≫ z = w) (hw' : u ≫ z' = w') (hm : u ≫ s = m) :
    Fiber.reindex (congrArg Over.Hom.left hw') (congrArg Over.Hom.left hw)
      (C.onFiber a h z s v t z' e) = C.onFiber a h w m v t w' d := by
  subst w w' m
  exact Fiber.reindex_transport _ _ _ _ _ _ _ _
    (congrArg Over.Hom.left (C.parameter_natural a h z' s u))
    (congrArg Over.Hom.left (C.parameter_natural a h z s u)) t

theorem onFiber_change (m : T ⟶ base k B) (i : A →ₐ[k] B) (hm : m ≫ change i = s)
    (e : z * (s ≫ v) = z') (d : z * (m ≫ change i ≫ v) = z') :
    C.onFiber a h z s v t z' e =
      C.onFiber b l z m (change i ≫ v) (C.shiftExtension a b h l v i t) z' d := by
  exact Fiber.transport_change (C.along_fst i) (C.shift_square a b h l v i) t
    (C.shiftExtension a b h l v i t) (C.shiftMap_square a b h l v t i).choose_spec
    (C.parameter_first_left a h z' s) (C.parameter_first_left a h z s)
    (C.parameter_first_left b l z' m) (C.parameter_first_left b l z m)
    (C.parameter_shift_left a h z s v z' e)
    (congrArg Over.Hom.left (C.parameter_along a b h l z s m i hm))
    (congrArg Over.Hom.left (C.parameter_along a b h l z' s m i hm))
    (C.parameter_shift_left b l z m (change i ≫ v) z' d)

end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace
