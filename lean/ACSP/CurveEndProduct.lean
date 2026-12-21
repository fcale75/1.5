import ACSP.CurveEndEmbedding

/-! # Matrices of elliptic endomorphisms act on the product -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
open Inversion HamiltonCurve ProjectivePair Hermitian.QuaternionModel.Hamilton
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj Inversion.ProjectivePair.Cech
open LocalFrameMap PicardSystem
noncomputable section
open scoped Classical Quaternion
variable {k J : Type} [Field k] [IsAlgClosed k] [CharP k 2] [DecidableEq J] [Fintype J]
    {E P : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj P]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (p : J → (P ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) P p))
set_option maxHeartbeats 3400000

variable {c} (M : Matrix J J (curveEnd c))

def matrixOnPoints : (J → Points k) →+ (J → Points k) :=
  AddMonoidHom.mk' (fun x i => ∑ j, (M i j).val (x j)) (by
    intro x y
    funext i
    simp [Finset.sum_add_distrib])

omit [IsAlgClosed k] [CharP k 2] [DecidableEq J] in
theorem matrix_row (i : J) :
    (fun x => matrixOnPoints M x i) ∈ pointMaps (labels c p prod) c := by
  let a : J → ((J → Points k) → Points k) := fun j x => (M i j).val (x j)
  have act (j : J) : a j ∈ pointMaps (labels c p prod) c := by
    obtain ⟨f,h⟩ := (M i j).property
    refine ⟨p j ≫ f,fun x => ?_⟩
    change tuple c p prod (.ofAdd x) ≫ p j ≫ f = _
    rw [← Category.assoc,coordinate]
    exact h (x j)
  have eq : (fun x => matrixOnPoints M x i) = ∑ j, a j := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [eq]
  exact AddSubgroup.sum_mem _ fun j _ => act j

variable [IsProper P.hom] [IsReduced P.left]

omit [DecidableEq J] in
theorem matrix_morphism :
    ∃ (f : P ⟶ P) (_ : IsMonHom f), endAction c p prod f = matrixOnPoints M := by
  choose g hg using matrix_row p prod M
  let f : P ⟶ P := Fan.IsLimit.lift prod g
  have eq (x) : labels c p prod (.ofAdd x) ≫ f = labels c p prod (.ofAdd (matrixOnPoints M x)) := by
    apply Fan.IsLimit.hom_ext prod
    intro i
    rw [Category.assoc,Fan.IsLimit.fac prod g i]
    exact (hg i x).trans (coordinate c p prod (.ofAdd (matrixOnPoints M x)) i).symm
  have := SquareZero.hom_of_labels _ _ f (matrixOnPoints M) eq
  refine ⟨f,this,?_⟩
  apply AddMonoidHom.ext
  intro x
  exact Multiplicative.ofAdd.injective ((labels c p prod).injective
    ((endAction_apply c p prod f x).symm.trans (eq x)))

omit [IsAlgClosed k] [CharP k 2] [IsProper P.hom] [IsReduced P.left] in
theorem matrix_single (i j : J) (x : Points k) :
    matrixOnPoints M (Pi.single j x) i = (M i j).val x := by
  change ∑ l, (M i l).val ((Pi.single j x : J → Points k) l) = _
  rw [Finset.sum_eq_single j,Pi.single_eq_same]
  · intro l _ ne
    rw [Pi.single_eq_of_ne ne,map_zero]
  simp

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
