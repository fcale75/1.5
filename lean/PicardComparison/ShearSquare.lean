import CrossPull
import AmpleVanishing
import SymmetricLaws

/-! # A square identity without Riemann–Roch

Serre vanishing supplies the positive powers used by the shear argument.
No nonzero value of the Euler characteristic is needed.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
noncomputable section
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem (X ⊗ X).left B) (S : PicardProducts X)
local notation "x" => (CartesianMonoidalCategory.fst X X : X ⊗ X ⟶ X)
local notation "y" => (CartesianMonoidalCategory.snd X X : X ⊗ X ⟶ X)
attribute [local instance] PicardProducts.c PicardProducts.a

open Filter Polynomial
omit [IsCommMonObj X] in
include S in
theorem chi_negative_sq (a : A) (am : ample (P.rep a))
    (sym : P.pullClass P (inverseMap X) a = a) (van : high_vanishing P a) :
    chi P (-a) ^ 2 = chi P a ^ 2 := by
  obtain ⟨d,hd⟩ := symmetric_monomial P S a am sym van
  obtain ⟨p,hp⟩ := euler_integers P ⟨_,am⟩ a 0
  have eq : p = C (chi P a : ℝ) * Polynomial.X ^ d := by
    apply agree_large 0
    intro n _
    rw [← Int.cast_natCast,hp,add_zero,natCast_zsmul,hd,eval_mul,eval_C,eval_pow,eval_X,
      Int.cast_mul,Int.cast_pow]
  have t := hp (-1)
  rw [eq,eval_mul,eval_C,eval_pow,eval_X,neg_smul,one_smul,add_zero,Int.cast_neg,Int.cast_one] at t
  have w : (chi P (-a) : ℝ)^2 = (chi P a : ℝ)^2 := by
    rw [← t,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  exact_mod_cast w

variable [GrpObj (X ⊗ X)] [IsProper (X ⊗ X).hom] [AlgebraicGeometry.IsIntegral (X ⊗ X).left]

include S in
theorem cross_square
    (a : A) (am : ample (P.rep a)) (sym : P.pullClass P (inverseMap X) a = a)
    : chi Q (crossClass P Q a)^2 = (chi P a ^ 2)^2 := by
  have van := serre_vanishing P a am
  rw [chi_cross P Q S a am sym van,mul_pow,chi_negative_sq P S a am sym van,pow_two (chi P a ^ 2)]


end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.cross_square
