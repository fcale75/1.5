import ACSP.ShiftIsomorphism
import ACSP.LinePullbackAcyclic

/-! # The action of a single lifted translation on first cohomology -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstSpace
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (C : FirstSpace k) [GrpObj C.overSpace] (a : A →ₐ[k] k) (b : B →ₐ[k] k)
    (h : affineAcyclic (C.scalarLine A)) (l : affineAcyclic (C.scalarLine B))
open Module
set_option maxHeartbeats 2600000
variable (x : base k A ⟶ C.overSpace)

variable [CharP k 2] [FiniteDimensional k A] [FiniteDimensional k B]
    {V : Type} [AddCommGroup V] [Module k V] (j : V ≃ₗ[k] C.H1)
    (line : LocalFrameMap.locallyFreeOne C.L) (t : C.ShiftIso a h x)

def shiftOperator : (C.scalarExtension a j h line).Operator :=
  ⟨C.shiftMap a h x t,C.shiftMap_over a h x t⟩

omit [GrpObj C.overSpace] [CharP k 2] [FiniteDimensional k A] in
theorem line_after_change (line : LocalFrameMap.locallyFreeOne C.L)
    (A : Type) [CommRing A] [Algebra k A] : LineBundle (C.scalarLine A) := by
  apply line_of_free
  intro z
  let f := CategoryTheory.Limits.pullback.fst C.p (base k A).hom
  obtain ⟨U,hv,e,he⟩ := line (f z)
  exact ⟨f ⁻¹ᵁ U,hv,_,LocalFrameMap.inverseImage_frame f he⟩

variable {J : Type} [Fintype J] [DecidableEq J] (basis : Basis J k V)
theorem shift_unit : IsUnit ((C.shiftOperator a h x j line t).matrix basis) := by
  let r := C.shiftOperator a h x j line t
  have : IsIso r.m.f := C.shift_iso a h x
  have : IsIso r.m.lift := C.shiftMap_iso a h x t
  exact r.matrix_unit basis

theorem shift_matrix (i : A →ₐ[k] B) :
    (C.shiftOperator b l (change i ≫ x) j line (C.shiftExtension a b h l x i t)).matrix basis =
      ((C.shiftOperator a h x j line t).matrix basis).map i :=
  (C.shiftOperator a h x j line t).matrix_change basis _ i
    (C.alongMap a b h l i) (C.along_scalars a b h l i) (C.along_triangle a b h l i)
    (C.shiftMap_square a b h l x t i)

end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace
