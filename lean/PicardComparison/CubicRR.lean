import OriginEulerValue
import CubicDilation
import OriginInduction
import MatrixComplement
import PowerFan
import PrincipalReduction
import ACSP.AmpleCubicData

/-! # Riemann–Roch on all powers of the cubic without the index theorem -/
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

def RRonPowers (E : Var) : Prop :=
  ∀ (Y : Var) [GrpObj Y] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left],
    isPower E Y → ∀ {A : Type} [AddCommGroup A] (P : PicardSystem Y.left A)
    (S : PicardProducts Y) (D : DualVariety P S) (a : A),
    chi P a ^ 2 = (degree (D.polar a).left : ℤ)

theorem rr_of_origin {E : Var} [GrpObj E] [IsProper E.hom]
    [AlgebraicGeometry.IsIntegral E.left]
    {u : Multiplicative (Points k) ≃* (pt ⟶ E)} {C : Type} [AddCommGroup C]
    {R : PicardSystem E.left C} (O : OriginClass u R)
    (pol : (invariants k).principal (X := E) (R.rep O.base))
    (charts : curveCharts u R.rep O.base) (symm : R.pullClass R (inverseMap E) O.base = O.base)
    (rank : Module.rank ℤ (curveEnd u) ≤ 4) (models : integralPowers E)
    (T : PicardProducts E) (dim : numericalDimension E = 1)
    (square : ∃ d : ℕ, degree ((𝟙 E)^2).left = d^2) : RRonPowers E := by
  obtain ⟨F⟩ := PicardDual.hasDual_proved R T
  have unit : chi R O.base ^ 2 = 1 := by rw [origin_value O F dim pol.1 charts,one_pow]
  have degrees := cubic_degrees u F dim O.base pol.1
    (by rw [origin_value O F dim pol.1 charts]; exact one_ne_zero) square
  intro Y _ _ _ pow A _ Q S D a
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
  have prY : (invariants k).principal (X := Y) (Q.rep (powerOrigin O Q q)) :=
    (product q lim).principal R Q O.base pol
  have rr := rr_from_principal D dg comp _ prY
    (powerOrigin_symmetric O Q q symm) (origin_product O pol unit models J Q q lim)
  exact principal_rr D rr dg _ prY a

end
end ACSP.Polarization
#print axioms ACSP.Polarization.rr_of_origin
