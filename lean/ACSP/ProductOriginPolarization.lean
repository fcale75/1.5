import ACSP.CurveAxesMatrix
import ACSP.DeckCurveSymmetry

/-! # The product of the origin polarizations, restricted to one elliptic axis -/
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

def powerOrigin : A := ∑ i, R.pullClass Q (p i).left O.base

omit [DecidableEq J] in
theorem powerOrigin_symmetric (symm : R.pullClass R (inverseMap E) O.base = O.base) :
    Q.pullClass Q (inverseMap P) (powerOrigin O Q p) = powerOrigin O Q p := by
  rw [powerOrigin,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : inverseMap P ≫ (p i).left = (p i).left ≫ inverseMap E := by
    have e : (𝟙 P)⁻¹ ≫ p i = p i ≫ (𝟙 E)⁻¹ := by
      rw [GrpObj.inv_comp,GrpObj.comp_inv,Category.id_comp,Category.comp_id]
    exact congrArg Over.Hom.left e
  rw [← R.pull_comp Q Q,h,R.pull_comp R Q,symm]

omit [DecidableEq J] in
theorem powerOrigin_translate (x : J → Points k) :
    Q.pullClass Q (rightTranslate (labels c p prod (.ofAdd x))).left (powerOrigin O Q p)
      - powerOrigin O Q p = ∑ i, R.pullClass Q (p i).left (O.delta (x i)) := by
  rw [powerOrigin,map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← R.pull_comp Q Q,← Over.comp_left,translate_natural,Over.comp_left,
    R.pull_comp R Q,← map_sub]
  change R.pullClass Q (p i).left (R.pullClass R (rightTranslate
    (tuple c p prod (.ofAdd x) ≫ p i)).left O.base - O.base) = _
  rw [coordinate]
  rfl

theorem powerOrigin_axis (x : J → Points k) (i : J) :
    Q.pullClass R (axis p prod i).left
      (Q.pullClass Q (rightTranslate (labels c p prod (.ofAdd x))).left (powerOrigin O Q p)
        - powerOrigin O Q p) = O.delta (x i) := by
  rw [powerOrigin_translate,map_sum,Finset.sum_eq_single i]
  · have h : axis p prod i ≫ p i = 𝟙 E :=
      (Fan.IsLimit.fac prod (fun j => if j = i then 𝟙 E else 1) i).trans (by simp)
    rw [← R.pull_comp Q R,← Over.comp_left,h]
    exact R.pull_id _
  · intro j _ ne
    have h : axis p prod i ≫ p j = 1 :=
      (Fan.IsLimit.fac prod (fun l => if l = i then 𝟙 E else 1) j).trans (by simp [ne])
    rw [← R.pull_comp Q R,← Over.comp_left,h]
    exact R.at_one R _
  simp

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
