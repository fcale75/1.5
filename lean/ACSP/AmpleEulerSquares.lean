import ACSP.SnapperNondominant
import ACSP.SnapperAmpleTwist

/-! # The square of the Euler characteristic of an ample power -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order MonObj
open Inversion.ProjectivePair Cech Cech.LocalFrameMap PicardSystem
noncomputable section
set_option maxHeartbeats 2400000
open scoped ENat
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

def ampleRR : Prop := ∀ a : A, ample (P.rep a) →
    Euler.chi P a ^ 2 = (degree (D.polar a).left : ℤ)

def dilation (X : Over (Spec (CommRingCat.of k))) [GrpObj X] : Prop :=
  ∀ n : ℕ, 0 < n → degree ((𝟙 X)^n : X ⟶ X).left = (n ^ numericalDimension X)^2

omit [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [CharP k 2] in
theorem cl_product (x y : pt ⟶ D.B) : D.cl (x*y) = D.cl x + D.cl y := by
  simp [DualVariety.cl]

theorem polar_sum (a b : A) : D.polar (a+b) = D.polar a * D.polar b := by
  apply proper_ext
  intro x
  apply D.cl_injective
  rw [comp_mul,cl_product,D.polar_eval,D.polar_eval,D.polar_eval,map_add]
  abel

theorem polar_times (a : A) (n : ℕ) : D.polar (n • a) = ((𝟙 X)^n) ≫ D.polar a := by
  induction n with
  | zero =>
    apply proper_ext
    intro x
    apply D.cl_injective
    rw [D.polar_eval,zero_smul,map_zero,sub_self,pow_zero,one_comp,comp_one,D.cl_one]
  | succ n ih =>
    rw [succ_nsmul,polar_sum,ih,pow_succ,mul_comp,Category.id_comp]

theorem ample_square_power (rr : ampleRR D) (deg : dilation X) (a : A)
    (amp : ample (P.rep a)) (n : ℕ) (pos : 0 < n) :
    Euler.chi P (n • a)^2 = (Euler.chi P a * (n:ℤ)^numericalDimension X)^2 := by
  have := PrimeProduct.commutes X 2
  have := power_hom (X := X) n
  rw [rr _ (ample_power P _ amp n pos),mul_pow,rr a amp,polar_times,
    FiniteDegree.multiply rfl D.dimension.symm,deg n pos,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    mul_comm]

end
end ACSP.Polarization.Snapper
