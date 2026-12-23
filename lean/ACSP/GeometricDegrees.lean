import ACSP.GeometricIndex

/-! # Degrees using only geometric maps and their action on points -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
variable {k J I A C V : Type} [Field k] [CharP k 2] [Fintype I] [DecidableEq I]
    [DecidableEq J] [AddCommGroup A] [AddCommGroup C] [AddCommGroup V]
    {E Z Y L : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Z] [GrpObj Y] [GrpObj L]
    {c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} {O : OriginClass c R}
    [Fintype J] (p : J → (L ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) L p))
    (e : J ≃ I)
set_option maxHeartbeats 3900000
attribute [local instance] RepresentedIndex.b GeometricIndex.groupPic

structure GeometricDegrees
    (H : GeometricIndex O (fun i : I => CurveMap.axis p prod (e.symm i)) Z)
    (P : PicardSystem Z.left A) (embed : V →+ A)
    (v : Multiplicative V ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)) where
  degree : (Z ⟶ Y) → ℕ
  length : degreeByKernel degree
  middle : (L ⟶ Y) → ℕ
  power : (L ⟶ L) → ℕ
  back : (Y ⟶ L) → ℕ
  pre : ∀ f : L ⟶ Z, IsMonHom f → ∀ g : Z ⟶ Y, IsMonHom g →
    middle (f ≫ g) = H.index.euler.degree f * degree g
  post : ∀ f : L ⟶ Y, IsMonHom f → ∀ g : Y ⟶ L, IsMonHom g →
    power (f ≫ g) = middle f * back g
  dual_degree : ∀ f : L ⟶ Z, IsMonHom f → IsFinite f.left → Etale f.left →
    Surjective f.left → ∀ g : Y ⟶ L, IsMonHom g →
    (∀ i y, P.pullClass R (CurveMap.axis p prod i ≫ f).left (embed y) =
      O.delta (c.symm (v (.ofAdd y) ≫ g ≫ p i)).toAdd) → back g = H.index.euler.degree f
  agree : ∀ (r : Matrix I I (curveEnd c)) (f : L ⟶ L) [IsMonHom f],
    endAction c p prod f = matrixOnPoints (r.submatrix e e) → power f = H.data.δ r

variable {p prod e} {H : GeometricIndex O (fun i : I => CurveMap.axis p prod (e.symm i)) Z}
    {P : PicardSystem Z.left A} {embed : V →+ A}
    {v : Multiplicative V ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)}
    (D : GeometricDegrees p prod e H P embed v)
    [IsProper L.hom] [IsReduced L.left] [IsAlgClosed k]
    [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    (w : Omega k) (left : O.realizes w.left.endomorphism)
    (right : O.realizes w.right.endomorphism) (rank : Module.rank ℤ (curveEnd c) ≤ 4)

include D in
theorem GeometricDegrees.rational :
    Nonempty (PowerDegrees p prod e (H.rational w left right rank) P embed v) := by
  choose f hom eq using fun r : Matrix I I (curveEnd c) =>
    matrix_morphism p prod (r.submatrix e e)
  have act (r : Matrix I I (curveEnd c)) (i j : J) :
      curveEntry w (fun x => endAction c p prod (f r) (Pi.single j x) i)
        (curveEnd.embedding O w left right rank (r (e i) (e j))) := by
    simp only [eq,matrix_single,Matrix.submatrix_apply]
    exact curveEnd.embedding_entry O w left right rank _
  let : ∀ r : (H.rational w left right rank).R, IsMonHom (f r) := hom
  exact ⟨⟨D.degree,D.length,D.middle,D.power,D.back,D.pre,D.post,D.dual_degree,
    f,act,fun r => D.agree r (f r) (eq r)⟩⟩

end
end ACSP.Inversion.ProjectivePair.Cech
