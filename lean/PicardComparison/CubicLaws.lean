import CubicRR
import PowerInduction

/-! # Theorem A reduces to pairs without a common splitting -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory Snapper
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
local notation "Var" => Over (Spec (CommRingCat.of k))

def PairIndexOnPowers (E : Var) : Prop :=
  ∀ (Y : Var) [GrpObj Y] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left],
    isPower E Y → HasAmple Y → PairIndex Y

def NonampleIndexOnPowers (E : Var) : Prop :=
  ∀ (Y : Var) [GrpObj Y] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left],
    isPower E Y → HasAmple Y → NonampleIndex Y

theorem NonampleIndexOnPowers.pair {E : Var} [GrpObj E] [IsProper E.hom]
    [AlgebraicGeometry.IsIntegral E.left] (r : NonampleIndexOnPowers E)
    (deg : dilation E) : PairIndexOnPowers E := by
  intro Y _ _ _ pow amp
  apply (r Y pow amp).pair
  · obtain ⟨J,_,p,⟨pr⟩⟩ := pow
    obtain ⟨q,_,⟨lim⟩⟩ := translate_projections p pr
    have := PrimeProduct.commutes E 2
    have := PrimeProduct.commutes Y 2
    exact fan_dilation q lim deg
  · intro B _ Q
    have := PrimeProduct.commutes Y 2
    obtain ⟨_,_,_,⟨T⟩⟩ := LineHom.picardGroupFunctor.varieties (poincare_proved k) Y
    exact ⟨T,PicardDual.hasDual_proved Q T⟩

def HigherIndexOnPowers (E : Var) : Prop :=
  ∀ (Y : Var) [GrpObj Y] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left],
    isPower E Y → HasAmple Y → 2 ≤ FiniteDegree.numericalDimension Y → HigherIndex Y

theorem HigherIndexOnPowers.nonample {E : Var} [GrpObj E] [IsProper E.hom]
    [AlgebraicGeometry.IsIntegral E.left] (r : HigherIndexOnPowers E)
    (deg : dilation E) : NonampleIndexOnPowers E := by
  intro Y _ _ _ pow amp
  apply of_higher_index (r Y pow amp)
  · obtain ⟨J,_,p,⟨pr⟩⟩ := pow
    obtain ⟨q,_,⟨lim⟩⟩ := translate_projections p pr
    have := PrimeProduct.commutes E 2
    have := PrimeProduct.commutes Y 2
    exact fan_dilation q lim deg
  · intro B _ Q
    have := PrimeProduct.commutes Y 2
    obtain ⟨_,_,_,⟨T⟩⟩ := LineHom.picardGroupFunctor.varieties (poincare_proved k) Y
    exact ⟨T,PicardDual.hasDual_proved Q T⟩

theorem PairIndexOnPowers.products {E : Var} (r : PairIndexOnPowers E)
    (rr : RRonPowers E) : ProductLaws E where
  power := by
    intro Y _ _ _ pow amp
    refine ⟨⟨?_⟩,⟨?_⟩⟩
    · intro A _ P
      have := PrimeProduct.commutes Y 2
      obtain ⟨_,_,_,⟨T⟩⟩ := LineHom.picardGroupFunctor.varieties
        (poincare_proved k) Y
      obtain ⟨D⟩ := PicardDual.hasDual_proved P T
      exact translated_index D (r Y pow amp) (rr Y pow P T D)
    · intro A _ P S D a _ _
      exact rr Y pow P S D a

end ACSP.Polarization

namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
open OddCohomology
noncomputable section
open scoped Classical

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] [Algebra (ZMod 2) k]
    [Algebra.IsAlgebraic (ZMod 2) k]
set_option maxHeartbeats 4800000

open Polarization
attribute [local instance] PicardProducts.c PicardProducts.a

theorem ample_cubic_of_curve (E : Over (Spec (CommRingCat.of k))) [g : GrpObj E]
    [pr : IsProper E.hom] [geom : GeometricallyIntegral E.hom]
    (u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (j : Spec (CommRingCat.of (Pole.R k)) ⟶ E.left) [op : IsOpenImmersion j]
    (dim : (invariants k).dim E = 1)
    (hbase : j ≫ E.hom = Spec.map (CommRingCat.ofHom (Pole.scalar k)))
    (pts : ∀ x y h, Spec.map (CommRingCat.ofHom (Pole.value h)) ≫ j =
      (u (.ofAdd (.some x y h))).left)
    (r : UnsplitIndexOnPowers E) (univ : poincareExistence k) : polarizedCubic k := by
  have integ := GeometricallyIntegral.isIntegral_of_subsingleton E.hom
  let H := affineModel u j hbase pts
  refine ⟨E,g,pr,integ,u,j,op,hbase,pts,integral_powers E,?_⟩
  intro C _ R T O charts
  have pol := ACSP.OriginDivisor.principal O T H charts
  have rank := curveEnd.rank_bound u H
  have := SquareZero.comm_of_points u
  have reps := R.representatives T.double T.triple (T.universal.faces R T.double T.triple) u
  have symm : R.pullClass R (inverseMap E) O.base = O.base :=
    curve_symmetric u R.rep O.base reps charts
  obtain ⟨w⟩ := has_omega k
  obtain ⟨i,act⟩ := TateQuotient.CurveMap.generator u j hbase pts w.left
  have sq := Snapper.two_square u w.left i act
  have rr := rr_of_origin O pol charts symm rank (integral_powers E) T dim sq
  obtain ⟨F⟩ := PicardDual.hasDual_proved R T
  have deg := Snapper.cubic_degrees u F dim O.base pol.1
    (by rw [Snapper.origin_value O F dim pol.1 charts]; exact one_ne_zero) sq
  have pairs : PairIndexOnPowers E := r.pair O pol rank deg
  have laws := (pairs.products rr).toInputs u
  have idx : projectiveIndexLaws (E := E) (u := u) (R := R) O :=
    ample_cubic_index_on_powers (E := E) (u := u) (R := R) O T laws univ dim pol charts
  have realizes (s : Shift k) : O.realizes s.endomorphism := by
    obtain ⟨f,act⟩ := TateQuotient.CurveMap.generator u j hbase pts s
    exact ⟨f,TateQuotient.Divisor.fixes u R T charts s f act,act⟩
  exact ⟨(HasDual.principalClosed laws.curve.dual).on_curve O T pol,
    fun w => idx.rational rank w (realizes w.left) (realizes w.right)⟩

end
end ACSP.Inversion.ProjectivePair.Cech
#print axioms ACSP.Polarization.HigherIndexOnPowers.nonample
#print axioms ACSP.Polarization.NonampleIndexOnPowers.pair
#print axioms ACSP.Polarization.PairIndexOnPowers.products
#print axioms ACSP.Inversion.ProjectivePair.Cech.ample_cubic_of_curve
