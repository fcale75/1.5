import ACSP.DihedralInfinitesimalPower
import Mathlib.RingTheory.Etale.Field

/-! # The coordinate algebra of the kernel of [n] is unramified when n is a unit -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion SquareZero ACSP.TwoLines.FiniteKernel
noncomputable section
set_option maxHeartbeats 2000000
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E] {n : ℕ}
    (e : base k R ≅ equalizer ((𝟙 E)^n) (1 : E ⟶ E))
local notation "K" => equalizer ((𝟙 E)^n) (1 : E ⟶ E)
local notation "inc" => equalizer.ι ((𝟙 E)^n) (1 : E ⟶ E)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

theorem kernel_killed {X : Over (Spec (CommRingCat.of k))} (x : X ⟶ K) :
    (x ≫ inc)^n = 1 := by
  have h := equalizer.condition ((𝟙 E)^n) (1 : E ⟶ E)
  rw [comp_pow,Category.comp_id,comp_one] at h
  rw [← comp_pow,h,comp_one]

include e in
theorem torsion_unramified [IsCommMonObj E] (unit : (n : k) ≠ 0) :
    Algebra.FormallyUnramified k R := by
  apply Algebra.FormallyUnramified.iff_comp_injective.mpr
  intro A _ _ I sq a b eq
  let x := points e A a ≫ inc
  let y := points e A b ≫ inc
  have red : change (Ideal.Quotient.mkₐ k I) ≫ (x * y⁻¹) = 1 := by
    rw [comp_mul,GrpObj.comp_inv]
    unfold x y
    rw [← Category.assoc,← Category.assoc,← points_natural,← points_natural,eq,mul_inv_cancel]
  have kill : (x * y⁻¹)^n = 1 := by
    rw [mul_pow,inv_pow,kernel_killed,kernel_killed,inv_one,_root_.one_mul]
  have h : x = y := mul_inv_eq_one.mp (kernel_no_torsion I sq _ red unit kill)
  exact (points e A).injective ((cancel_mono inc).mp h)

end
end ACSP.Arithmetic.Dihedral
