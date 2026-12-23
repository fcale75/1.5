import DivisiblePolynomial
import DualExistence

/-! # Euler characteristic does not see translation-invariant twists -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [GrpObj X] {A : Type} [AddCommGroup A]
    {P : PicardSystem X.left A} {S : PicardProducts X}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

open OAI.NumberTheory.Transcendence PeriodRelations.ModularPeriods AGp

theorem divisible_points (n : ℕ) (hn : n ≠ 0) (x : pt ⟶ X) :
    ∃ y : pt ⟶ X, y^n = x := by
  have := Inversion.PrimeProduct.commutes X 2
  have := ACSP.smooth_group X
  let : IsSFT X.hom := {}
  let G := fromCommOver X
  have a : G.AbVar := group_abvar X
  have : DualExistence := dualExistence
  have t : (G.overGrp : GrpObj X) = ‹GrpObj X› := overGrp_fromCommOver X
  rw [← t]
  let e : Sec G (𝟙 (Sp k)) ≃+ Additive (pt ⟶ G.over) := Sec.pushOver
  obtain ⟨y,hy⟩ := PicardDual.divisible_sec a hn (e.symm (.ofMul x))
  refine ⟨(e y).toMul,?_⟩
  have eq := congrArg e hy
  rw [map_nsmul,AddEquiv.apply_symm_apply] at eq
  exact congrArg Additive.toMul eq

include D in
theorem chi_fixed (amp : HasAmple X) (a b : A)
    (fixed : ∀ t : pt ⟶ X, P.pullClass P (rightTranslate t).left b = b) :
    Euler.chi P (b + a) = Euler.chi P a := by
  apply constant_of_divisible (Euler.chi P) a b (fun c => euler_line amp c a)
  obtain ⟨w,rfl⟩ := (D.image _).mpr fixed
  intro n hn
  obtain ⟨y,hy⟩ := divisible_points n hn (D.points (.ofAdd w))
  obtain ⟨z,rfl⟩ := D.points.surjective y
  rw [← map_pow] at hy
  refine ⟨D.incl z.toAdd,?_⟩
  rw [← map_nsmul]
  exact congrArg D.incl (congrArg Multiplicative.toAdd (D.points.injective hy))

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.chi_fixed
