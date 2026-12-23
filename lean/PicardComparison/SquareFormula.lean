import SquareChange
import EulerGrid

/-! # Homogeneity from the change of coordinates on the square -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
noncomputable section
set_option maxHeartbeats 2500000

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [GrpObj (X ⊗ X)] [IsProper (X ⊗ X).hom] [AlgebraicGeometry.IsIntegral (X ⊗ X).left]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem (X ⊗ X).left B) (S : PicardProducts X)

local notation "π₁" => (CartesianMonoidalCategory.fst X X : X ⊗ X ⟶ X)
local notation "π₂" => (CartesianMonoidalCategory.snd X X : X ⊗ X ⟶ X)

include S in
theorem homogeneous_from_product (amp : HasAmple X) (amp' : HasAmple (X ⊗ X))
    (a : A) (sym : P.pullClass P (inverseMap X) a = a)
    (iso : ∀ b : B, chi Q (Q.pullClass Q (squareChange X).hom.left b) = chi Q b)
    {d : ℕ} (large : ∀ n m : ℕ, d ≤ n → d ≤ m →
      chi Q (n • P.pullClass Q (π₁).left a + m • P.pullClass Q (π₂).left a) =
        chi P (n • a) * chi P (m • a)) :
    ∃ r : ℕ, ∀ n : ℕ, chi P (n • a) = chi P a * (n:ℤ)^r := by
  let u := P.pullClass Q (π₁).left a
  let v := P.pullClass Q (π₂).left a
  have ext := extend_product P Q amp amp' a u v large
  obtain ⟨p,hp⟩ := euler_integers P amp a 0
  simp only [add_zero] at hp
  have eq : ∀ t : ℕ, p.eval (-6 * (t:ℝ)) * p.eval (t:ℝ) =
      p.eval (-2 * (t:ℝ)) * p.eval (3 * (t:ℝ)) := by
    intro t
    have e := iso ((t:ℤ) • ((-6:ℤ) • u + v))
    have ch :=  squareChange_pull P Q S a sym
    rw [map_zsmul,ch,smul_add,smul_add,smul_smul,smul_smul,smul_smul,
      ext,ext] at e
    rw [show -6 * (t:ℝ) = (((t:ℤ)*(-6):ℤ):ℝ) by push_cast; ring,
        show -2 * (t:ℝ) = (((t:ℤ)*(-2):ℤ):ℝ) by push_cast; ring,
        show 3 * (t:ℝ) = (((t:ℤ)*3:ℤ):ℝ) by push_cast; ring,
        ← Int.cast_natCast (R := ℝ) t,hp,hp,hp,hp]
    exact_mod_cast e.symm
  have h := monomial_of_square p eq
  refine ⟨p.natDegree,fun n => ?_⟩
  have e := hp (n:ℤ)
  have b := hp 1
  rw [h,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,
    Int.cast_one,one_pow,mul_one,one_smul] at b
  rw [h,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,
    b,natCast_zsmul] at e
  exact_mod_cast e.symm

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.homogeneous_from_product
