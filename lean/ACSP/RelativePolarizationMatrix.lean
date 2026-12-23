import ACSP.ProductOriginPolarization
import ACSP.PowerMatrixDegree

/-! # Polarization of an arbitrary class relative to the principal product -/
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
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- Compare the two homomorphisms to the dual using translation of
line bundles. For a principal H this means f = λ_H⁻¹ λ_a. -/
def relativePolarization (Q : PicardSystem P.left A) (H a : A) (f : P ⟶ P) : Prop :=
  ∀ z : pt ⟶ P, Q.pullClass Q (rightTranslate z).left a - a =
    Q.pullClass Q (rightTranslate (z ≫ f)).left H - H

variable {a : A} {f : P ⟶ P} [IsMonHom f]

theorem relative_axis (h : relativePolarization Q (powerOrigin O Q p) a f)
    (i j : J) (x : Points k) :
    axisDifference (u := c) (R := R) Q a (axis p prod i) (axis p prod j) x =
      O.delta ((axisEnd c p prod f i j).val x) := by
  rw [axisDifference,h,on_axis,endAction_apply,powerOrigin_axis]
  rfl

variable {I : Type} (e : J ≃ I)
    (F : A → (P ⟶ P)) [∀ a, IsMonHom (F a)]
    (rel : ∀ a, relativePolarization Q (powerOrigin O Q p) a (F a))
    [CharP k 2] [IsAlgClosed k] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    (T : PicardProducts E)

include rel T in
theorem axisMatrix_add (a b : A) :
    axisMatrix c p prod e (F (a+b)) =
      axisMatrix c p prod e (F a) + axisMatrix c p prod e (F b) := by
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  apply O.injective
  let v := e.symm i
  let w := e.symm j
  change O.delta ((axisEnd c p prod (F (a+b)) v w).val x) =
    O.delta ((axisEnd c p prod (F a) v w).val x + (axisEnd c p prod (F b) v w).val x)
  rw [O.add T,← relative_axis O Q p prod (rel (a+b)),← relative_axis O Q p prod (rel a),
    ← relative_axis O Q p prod (rel b)]
  unfold axisDifference
  rw [map_add,add_sub_add_comm,map_add]

include rel in
omit [CharP k 2] [IsAlgClosed k] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left] in
theorem axisMatrix_principal [DecidableEq I] :
    axisMatrix c p prod e (F (powerOrigin O Q p)) = 1 := by
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  apply O.injective
  change O.delta ((axisEnd c p prod (F (powerOrigin O Q p)) (e.symm i) (e.symm j)).val x) = _
  rw [← relative_axis O Q p prod (rel _),axisDifference,on_axis,powerOrigin_axis]
  by_cases h : i = j
  · subst j
    rw [Pi.single_eq_same,Matrix.one_apply_eq]
    rfl
  · rw [Pi.single_eq_of_ne (e.symm.injective.ne h),Matrix.one_apply_ne h]
    rfl

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
