import ACSP.ShiftFiberMap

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

/-- Evaluate commuting maps of a bundle on a parallelogram of points. -/
theorem onFiber_square (u : base k A ⟶ C.overSpace) (j : C.ShiftIso a h u)
    (sq : Map.square (C.shiftMap a h u j) (C.shiftMap a h v t)
      (C.shiftMap a h v t) (C.shiftMap a h u j))
    (w w' : T ⟶ C.overSpace) (e : z * (s ≫ v) = z') (f : z * (s ≫ u) = w)
    (g : z' * (s ≫ u) = w') (d : w * (s ≫ v) = w') :
    C.onFiber a h z' s u j w' g ≪≫ C.onFiber a h z s v t z' e =
      C.onFiber a h w s v t w' d ≪≫ C.onFiber a h z s u j w f := by
  exact Fiber.transport_square sq.choose j t t j sq.choose_spec
    (C.parameter_first_left a h w' s) (C.parameter_first_left a h z' s)
    (C.parameter_first_left a h z s) (C.parameter_first_left a h w s)
    (C.parameter_shift_left a h z' s u w' g)
    (C.parameter_shift_left a h z s v z' e)
    (C.parameter_shift_left a h w s v w' d)
    (C.parameter_shift_left a h z s u w f)

end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace
