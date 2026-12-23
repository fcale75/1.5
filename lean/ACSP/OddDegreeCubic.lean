import ACSP.AmpleToPrincipalRR
import ACSP.DihedralKernelLength
import ACSP.CurveOddTorsion

/-! # The degree of odd multiplication from the geometric torsion count -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order MonObj
open Inversion.ProjectivePair Cech Cech.LocalFrameMap PicardSystem
noncomputable section
set_option maxHeartbeats 2400000
open scoped ENat Classical
variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "o" => IsLocalRing.closedPoint k
variable {A : Type} [AddCommGroup A] (P : PicardSystem X.left A)
attribute [local instance] PicardProducts.c PicardProducts.a
open FiniteDegree Inversion Arithmetic.HamiltonSplit TateQuotient CurveMap
variable [CharP k 2]

attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral DualVariety.groupW
variable {P} {S : PicardProducts X} (D : DualVariety P S)

open HamiltonCurve CategoryTheory.Limits


open ACSP.TwoLines.FiniteKernel Arithmetic.Dihedral

theorem odd_degree (u : Multiplicative (HamiltonCurve.Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)) (n : ℕ) (odd : Odd n)
    (nz : degree ((𝟙 X)^n : X ⟶ X).left ≠ 0) :
    degree ((𝟙 X)^n : X ⟶ X).left = n^2 := by
  have := PrimeProduct.commutes X 2
  have unit : (n : k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k 2]
    exact odd.not_two_dvd_nat
  let K := equalizer ((𝟙 X)^n) (1 : X ⟶ X)
  obtain ⟨fin,len⟩ := (predicates k).isogenies.length (X := X) (Y := X) rfl _ (power_hom n) nz
  obtain ⟨R,_,_,_,⟨e⟩⟩ := coordinates (R := k) (H := K)
  have := torsion_unramified e unit
  have size := len R ⟨e⟩
  let w : HamiltonCurve.Points k ≃ (pt ⟶ X) := Multiplicative.ofAdd.trans u.toEquiv
  have hw (x : HamiltonCurve.Points k) : n • x = 0 ↔ w x ^ n = 1 := by
    have a : u (.ofAdd (n • x)) = w x ^ n := by
      exact (congrArg u (ofAdd_nsmul n x)).trans (map_pow u (Multiplicative.ofAdd x) n)
    have z : u (.ofAdd 0) = 1 := u.map_one
    rw [← a,← z,u.injective.eq_iff]
    rfl
  let v : {x : HamiltonCurve.Points k // n • x = 0} ≃ {z : pt ⟶ X // z^n = 1} :=
    Equiv.subtypeEquiv w hw
  have c := Nat.card_congr (v.trans (kernel_points e).symm)
  rw [torsion_card k odd,unramified_count] at c
  rw [← c] at size
  change (degree ((𝟙 X)^n : X ⟶ X).left : ℤ) = ((n^2:ℕ):ℤ) at size
  exact_mod_cast size

end
end ACSP.Polarization.Snapper
