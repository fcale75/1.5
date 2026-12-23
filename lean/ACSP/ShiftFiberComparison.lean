import ACSP.ShiftFiberParameters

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

theorem onFiber_specialize (n : T ⟶ base k A) (m : T ⟶ base k B)
    (i j : A →ₐ[k] B) (hi : m ≫ change i = s) (hj : m ≫ change j = n)
    (sq : Map.square (C.shiftAt a b h l v t j) (C.shiftAt a b h l v t i)
      (C.shiftAt a b h l v t i) (C.shiftAt a b h l v t j))
    (w w' : T ⟶ C.overSpace) (e : z * (s ≫ v) = z') (f : z * (n ≫ v) = w)
    (g : z' * (n ≫ v) = w') (d : w * (s ≫ v) = w') :
    C.onFiber a h z' n v t w' g ≪≫ C.onFiber a h z s v t z' e =
      C.onFiber a h w s v t w' d ≪≫ C.onFiber a h z n v t w f := by
  have e' : z * (m ≫ change i ≫ v) = z' := by rw [← Category.assoc,hi,e]
  have f' : z * (m ≫ change j ≫ v) = w := by rw [← Category.assoc,hj,f]
  have g' : z' * (m ≫ change j ≫ v) = w' := by rw [← Category.assoc,hj,g]
  have d' : w * (m ≫ change i ≫ v) = w' := by rw [← Category.assoc,hi,d]
  rw [C.onFiber_change a b h l z' n v t w' m j hj g g',
    C.onFiber_change a b h l z s v t z' m i hi e e',
    C.onFiber_change a b h l w s v t w' m i hi d d',
    C.onFiber_change a b h l z n v t w m j hj f f']
  exact C.onFiber_square b l z m _ _ z' _ _ sq w w' e' f' g' d'

end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace
