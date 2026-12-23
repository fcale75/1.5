import ACSP.AbelianIndexDescent

/-! # Constructing the geometric index from the product polarization -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
open Inversion HamiltonCurve ProjectivePair.Cech LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
open scoped Classical
variable {k J A B : Type} [Field k]
    [AddCommGroup A] [AddCommGroup B] [Fintype J] [DecidableEq J]
    {E P : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj P]
    {c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
set_option maxHeartbeats 2600000
open PicardSystem
variable {R : PicardSystem E.left B} (O : OriginClass c R)
    (Q : PicardSystem P.left A) (p : J → (P ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) P p))
open Inversion.Index
variable {I : Type} [Fintype I] [DecidableEq I] (e : J ≃ I)
    [CharP k 2] [IsAlgClosed k] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    [IsProper P.hom] [IsReduced P.left] (T : PicardProducts E)
variable {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    {D : AbelianInvariants k}
    (U : AbelianIndexLaw D P) (V : AbelianIndexLaw D Z)
    (cov : ∀ f : P ⟶ Z, IsFinite f.left → Etale f.left → Surjective f.left →
      AbelianCoverLaw D P Z f)
    (dim : D.dim P = Fintype.card J)
    (pol : D.principal (X := P) (Q.rep (powerOrigin O Q p)))
    (symm : R.pullClass R (inverseMap E) O.base = O.base)
    (degrees : PowerDegree p) (agree : degrees.deg = D.degree)
    (products : PicardProducts P)
    {C : Type} [AddCommGroup C] (W : PicardSystem Z.left C)

attribute [local instance] GeometricIndex.groupPic RepresentedIndex.b

include U V cov dim pol symm agree T products W in
theorem product_geometric_index :
    ∃ H : GeometricIndex O (fun i : I => axis p prod (e.symm i)) Z,
      H.index.euler.degree = D.degree ∧
      ∀ (r : Matrix I I (curveEnd c)) (f : P ⟶ P) [IsMonHom f],
        endAction c p prod f = matrixOnPoints (r.submatrix e e) → D.degree f = H.data.δ r := by
  have h := U.rr Q (powerOrigin O Q p) pol
  rw [dim,← agree] at h
  obtain ⟨F⟩ := h
  let M := F.matrixData O Q p prod e T degrees
  have dx : D.dim P = Fintype.card I := dim.trans (Fintype.card_congr e)
  have chi (a : A) : M.χ a = coherentEuler P.hom (D.dim P) (Q.rep a) := by
    rw [dim]
    rfl
  let H := AbelianIndexLaw.descent Q W M U V cov dx pol chi
  let L : RepresentedIndex P Z M :=
    ⟨C,Q,W,products,powerOrigin_symmetric O Q p symm,H⟩
  refine ⟨⟨A,M,L,F.entries O Q p prod e T degrees⟩,rfl,?_⟩
  intro r f _ act
  exact (congrFun agree f).symm.trans (F.agrees O Q p prod e T degrees r f act)

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
