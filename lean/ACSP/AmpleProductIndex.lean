import ACSP.AmpleIndexDescent

namespace ACSP.Polarization
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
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
    [IsProper P.hom] [AlgebraicGeometry.IsIntegral P.left] [IsCommMonObj P] (T : PicardProducts E)
variable {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]
    (laws : AmpleInputs k) (univ : poincareExistence k)
    (dim : (invariants k).dim P = Fintype.card J)
    (pol : (invariants k).principal (X := P) (Q.rep (powerOrigin O Q p)))
    (symm : R.pullClass R (inverseMap E) O.base = O.base)
    (degrees : PowerDegree p) (agree : degrees.deg = (invariants k).degree)
    (products : PicardProducts P)
    {C : Type} [AddCommGroup C] (W : PicardSystem Z.left C)

attribute [local instance] GeometricIndex.groupPic RepresentedIndex.b

include laws univ dim pol symm agree T products W in
theorem ample_product_index (amp : HasAmple Z) :
    ∃ H : GeometricIndex O (fun i : I => CurveMap.axis p prod (e.symm i)) Z,
      H.index.euler.degree = (invariants k).degree ∧
      ∀ (r : Matrix I I (curveEnd c)) (f : P ⟶ P) [IsMonHom f],
        endAction c p prod f = matrixOnPoints (r.submatrix e e) → (invariants k).degree f = H.data.δ r := by
  have dil := power_dilation p degrees agree dim
  have h := (laws.principal_law univ Q _ pol dil).rr Q (powerOrigin O Q p) pol
  rw [dim,← agree] at h
  obtain ⟨F⟩ := h
  let M := F.matrixData O Q p prod e T degrees
  have dx : (invariants k).dim P = Fintype.card I := dim.trans (Fintype.card_congr e)
  have chi (a : A) : M.χ a = coherentEuler P.hom ((invariants k).dim P) (Q.rep a) := by
    rw [dim]
    rfl
  let H := laws.descent Q W univ products M dx pol (powerOrigin_symmetric O Q p symm)
    (finite_multiplication p degrees agree) dil chi amp
  let L : RepresentedIndex P Z M :=
    ⟨C,Q,W,products,powerOrigin_symmetric O Q p symm,H⟩
  refine ⟨⟨A,M,L,F.entries O Q p prod e T degrees⟩,rfl,?_⟩
  intro r f _ act
  exact (congrFun agree f).symm.trans (F.agrees O Q p prod e T degrees r f act)

end
end ACSP.Polarization
