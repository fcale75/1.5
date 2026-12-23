import ShearSquare

/-! # Riemann–Roch from the degree formula for a single class on the square

There is no assumption about the degrees of the dual maps. Under the
principal polarization the universal class is the normalized addition
bundle. Its pullback by (1,g) is the analogous bundle for the class
whose polarization is g followed by the principal polarization.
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

open Inversion.Index FiniteDegree
variable [GrpObj (X ⊗ X)] [IsProper (X ⊗ X).hom] [AlgebraicGeometry.IsIntegral (X ⊗ X).left]
variable {P S} (D : DualVariety P S)
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral DualVariety.groupW

theorem rr_from_cross (idx : SymmetricIndex X)
    (h : A) (pr : (invariants k).principal (X := X) (P.rep h))
    (fixed : P.pullClass P (inverseMap X) h = h) (unit : chi P h ^ 2 = 1)
    (scale : ∀ g : X ⟶ X, IsMonHom g →
      chi Q (Q.pullClass Q (secondMap g).left (crossClass P Q h)) =
      (degree g.left : ℤ) * chi Q (crossClass P Q h))
    (a : A) (am : ample (P.rep a)) (sym : P.pullClass P (inverseMap X) a = a) :
    chi P a ^ 2 = (degree (D.polar a).left : ℤ) := by
  have nz : chi P h ≠ 0 := fun e => by rw [e] at unit; norm_num at unit
  have sq := cross_square P Q S idx h pr.1 fixed nz
  obtain ⟨g,hg,fac⟩ := polar_factor D h a pr
  have eq := scale g hg
  rw [cross_pull Q D h a g fac,degree_normalization D h a pr g fac] at eq
  apply (sq_eq_sq₀ (sq_nonneg _) (Nat.cast_nonneg _)).mp
  rw [← sq a am sym,eq,mul_pow,sq h pr.1 fixed,unit,one_pow,_root_.mul_one]

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.rr_from_cross
