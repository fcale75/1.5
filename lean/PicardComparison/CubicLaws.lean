import CubicDilation
import OriginInduction
import MatrixComplement
import PowerFan
import PrincipalReduction
import ACSP.AmpleCubicData

/-! # From the Euler number of the origin on the cubic to all ample classes -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj MonoidalCategory
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
open Inversion HamiltonCurve ProjectivePair.Cech LocalFrameMap PicardSystem Snapper Euler
noncomputable section
open scoped Classical
set_option maxHeartbeats 4200000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
local notation "Var" => Over (Spec (CommRingCat.of k))
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

structure CubicLaws (E : Var) : Prop where
  index : IndexOnPowers E
  origin : ∀ [GrpObj E] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    (u : Multiplicative (Points k) ≃* (pt ⟶ E)) {C : Type} [AddCommGroup C]
    (R : PicardSystem E.left C) (O : OriginClass u R),
    curveCharts u R.rep O.base → chi R O.base ^ 2 = 1

theorem CubicLaws.products {E : Var} [GrpObj E] [IsProper E.hom]
    [AlgebraicGeometry.IsIntegral E.left] (r : CubicLaws E)
    {u : Multiplicative (Points k) ≃* (pt ⟶ E)} {C : Type} [AddCommGroup C]
    {R : PicardSystem E.left C} (O : OriginClass u R)
    (pol : (invariants k).principal (X := E) (R.rep O.base))
    (charts : curveCharts u R.rep O.base) (symm : R.pullClass R (inverseMap E) O.base = O.base)
    (rank : Module.rank ℤ (curveEnd u) ≤ 4) (models : integralPowers E)
    (T : PicardProducts E) (dim : numericalDimension E = 1)
    (square : ∃ d : ℕ, degree ((𝟙 E)^2).left = d^2) : ProductLaws E := by
  have single : isPower E E := by
    refine ⟨Unit,inferInstance,fun _ => 𝟙 E,⟨Fan.IsLimit.mk _ (fun s => s.proj ()) ?_ ?_⟩⟩
    · intro s j
      exact Category.comp_id _
    · intro s m hm
      simpa using hm ()
  have ie := r.index E single ⟨_,pol.1⟩
  have unit := r.origin u R O charts
  obtain ⟨F⟩ := PicardDual.hasDual_proved R T
  have degrees := cubic_degrees u F ie dim O.base pol.1
    (by intro z; rw [z] at unit; norm_num at unit) square
  constructor
  ·
    intro Y _ _ _ pow amp
    have idx := r.index Y pow amp
    obtain ⟨J,_,p,⟨pr⟩⟩ := pow
    obtain ⟨q,hq,⟨lim⟩⟩ := translate_projections p pr
    have := PrimeProduct.commutes Y 2
    have := PrimeProduct.commutes E 2
    have : IsProper (Y ⊗ Y).hom := by rw [Over.tensorObj_hom]; infer_instance
    have := integral_square (X := Y)
    have : ∀ i, IsMonHom (doubled q i) := by
      intro i
      cases i <;> simp only [doubled,Sum.elim_inl,Sum.elim_inr] <;> infer_instance
    have comp := power_complements u (doubled q) (double_fan q lim) rank
    have dg := fan_dilation q lim degrees
    have sq : isPower E (Y ⊗ Y) := ⟨J ⊕ J,inferInstance,doubled q,⟨double_fan q lim⟩⟩
    refine ⟨idx,⟨?_⟩⟩
    intro A _ Q S D a am _
    have prY : (invariants k).principal (X := Y) (Q.rep (powerOrigin O Q q)) :=
      (product q lim).principal R Q O.base pol
    exact rr_from_principal D idx (fun {_} {_} => r.index _ sq) dg comp _ prY
      (powerOrigin_symmetric O Q q symm) (origin_product O pol ie unit r.index models J Q q lim) a am

end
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
    (r : CubicLaws E) (univ : poincareExistence k) : polarizedCubic k := by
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
  have laws := (r.products O pol charts symm rank (integral_powers E) T dim sq).toInputs u
  have idx : projectiveIndexLaws (E := E) (u := u) (R := R) O :=
    ample_cubic_index_on_powers (E := E) (u := u) (R := R) O T laws univ dim pol charts
  have realizes (s : Shift k) : O.realizes s.endomorphism := by
    obtain ⟨f,act⟩ := TateQuotient.CurveMap.generator u j hbase pts s
    exact ⟨f,TateQuotient.Divisor.fixes u R T charts s f act,act⟩
  exact ⟨(HasDual.principalClosed laws.curve.dual).on_curve O T pol,
    fun w => idx.rational rank w (realizes w.left) (realizes w.right)⟩

end
end ACSP.Inversion.ProjectivePair.Cech
#print axioms ACSP.Polarization.CubicLaws.products
#print axioms ACSP.Inversion.ProjectivePair.Cech.ample_cubic_of_curve
