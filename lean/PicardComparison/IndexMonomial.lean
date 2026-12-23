import ShearSquare
import ACSP.ThetaPolarMultiple
import ACSP.OddEtaleReduced
import SymmetricScale

/-! # Recovering the exponent from multiplication by three

The product argument gives a monomial. Its exponent is determined by
the rank of [3], because [3] is étale. No Riemann–Roch formula is used.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
open Filter Polynomial FiniteDegree OddCohomology
noncomputable section
set_option maxHeartbeats 2800000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A : Type} [AddCommGroup A] {P : PicardSystem X.left A} {S : PicardProducts X}
    (D : DualVariety P S) (idx : SymmetricIndex X)
attribute [local instance] PicardProducts.c PicardProducts.a DualVariety.grp
  DualVariety.proper DualVariety.integral DualVariety.groupW


def threeDegree (X : Over (Spec (CommRingCat.of k))) [GrpObj X] : Prop :=
  degree ((𝟙 X)^3 : X ⟶ X).left = (3 ^ numericalDimension X)^2

include S idx in
theorem symmetric_exponent (dg : threeDegree X) (a : A)
    (amp : ample (P.rep a)) (sym : P.pullClass P (inverseMap X) a = a)
    (nz : chi P a ≠ 0) (n : ℕ) :
    chi P (n • a) = chi P a * (n:ℤ)^numericalDimension X := by
  have := PrimeProduct.commutes X 2
  obtain ⟨r,hr⟩ := symmetric_monomial P S a amp sym (index_vanishing P idx _ amp nz)
  let j : OddIndex := ⟨3,by decide⟩
  let f := (𝟙 X)^j.n
  have et := SquareZero.odd_etale_reduced X
  have : Etale f.left := et j.n j.odd
  obtain ⟨fin,sur⟩ := multiplication_cover et j
  have finite := Finiteness.line_finite X amp
  obtain ⟨m,hm,bd⟩ := ample_bounds P P f finite finite a amp
  have eq : P.pullClass P f.left a = 9 • a := DualVariety.pull_symmetric_multiple (S := S) a sym 3
  rw [map_nsmul,eq,smul_smul] at bd
  have non (i : ℕ) (hi : 0 < i) : chi P (i • a) ≠ 0 := by
    rw [hr]
    exact mul_ne_zero nz (by positivity)
  have power (i t : ℕ) : chi P (t • i • a) = chi P (i • a) * (t:ℤ)^r := by
    rw [smul_smul,hr,hr,Nat.cast_mul,mul_pow]
    ring
  have up := non (m*9) (by positivity)
  obtain ⟨scale,_⟩ := monomial_scale P P finite finite _ _ _ bd up
    (index_vanishing P idx _ (ample_power P _ amp _ (by positivity)) up)
    (index_vanishing P idx _ (ample_power P _ amp m hm) (non m hm)) (power _) (power _)
  have deg : degree f.left = 9 ^ numericalDimension X := by
    change degree ((𝟙 X)^3 : X ⟶ X).left = _
    rw [show degree ((𝟙 X)^3 : X ⟶ X).left = _ from dg,← pow_mul,Nat.mul_comm,pow_mul]
    rfl
  rw [deg,hr,hr,Nat.cast_pow,Nat.cast_mul,mul_pow] at scale
  have exp : r = numericalDimension X := by
    apply Nat.pow_right_injective (show 2 ≤ 9 by decide)
    have e : (9:ℤ)^r = (9:ℤ)^numericalDimension X := by
      apply mul_left_cancel₀ (show chi P a * (m:ℤ)^r ≠ 0 from mul_ne_zero nz (by positivity))
      push_cast at scale
      linear_combination scale
    exact_mod_cast e
  rw [hr,exp]

end
end ACSP.Polarization.Snapper
