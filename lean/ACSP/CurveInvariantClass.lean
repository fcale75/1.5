import ACSP.ReturnCurveClass
import ACSP.CurveDoubling

/-! # Restrictions of invariant classes to the elliptic curve have degree zero -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
open HamiltonCurve Pole PrimeTate
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)

open Inversion.Integrality Hermitian.QuaternionModel.Hamilton Matrix
open scoped Quaternion
variable [Fintype J] [IsAlgClosed k]

open AlgebraicGeometry CategoryTheory MonObj ProjectivePair.Cech
open ProjectivePair.Cech.PicardSystem ProjectivePair.Cech.LocalFrameMap
variable {A C : Type} [AddCommGroup A] [AddCommGroup C]
    {Z E : Over (Spec (CommRingCat.of k))} [GrpObj Z] [GrpObj E]
    [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    (v : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))
    (P : PicardSystem Z.left A)
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} (O : OriginClass u R)
set_option maxHeartbeats 1100000

attribute [local instance] PicardProducts.c PicardProducts.a
open OddCohomology
variable (back : J → (Z ⟶ E)) (T : PicardProducts E)
    (coord : ∀ j (x : X), v (.ofAdd x) ≫ back j = u (.ofAdd (q.isogeny.toPower x j)))

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

include T in
theorem invariant_curve (c : C)
    (fix : ∀ x : pt ⟶ E, R.pullClass R (rightTranslate x).left c = c) :
    ∃ x, c = O.delta x := by
  obtain ⟨n,x,h⟩ := O.generates c
  change c = n • O.base + O.delta x at h
  have : CharZero (AddMonoid.End (Points k)) := end_char_zero k
  have zero : (n : AddMonoid.End (Points k)) = 0 := by
    apply AddMonoidHom.ext
    intro y
    refine (AddMonoid.End.intCast_apply n y).trans ?_
    apply O.injective
    let d := AddMonoidHom.mk' O.delta (O.add T)
    change d (n • y) = d 0
    rw [map_zsmul,map_zero]
    have e := fix (u (.ofAdd y))
    rw [h,map_add,map_zsmul,OriginClass.delta,R.difference_fixed T] at e
    change n • (R.pullClass R (rightTranslate (u (.ofAdd y))).left O.base - O.base) = 0
    rw [smul_sub,add_right_cancel e,sub_self]
  have hn : n = 0 := Int.cast_eq_zero.mp zero
  exact ⟨x,by simpa only [hn,zero_smul,zero_add] using h⟩

omit [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left] in
include T in
theorem invariant_restrict (a : A) (r : E ⟶ Z) [IsMonHom r]
    (fix : ∀ x : pt ⟶ Z, P.pullClass P (rightTranslate x).left a = a) :
    ∃ x, P.pullClass R r.left a = O.delta x := by
  apply invariant_curve O T
  intro x
  rw [← P.pull_comp R R,← Over.comp_left,translate_natural,Over.comp_left,
    P.pull_comp P R,fix]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
