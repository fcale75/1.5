import SquareDegree
import EulerSelfMap

/-! # Reduction to the product principal polarization

Only one numerical normalization on X is used. Scaling on its square
is proved from complementary endomorphisms and multiplication degrees.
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

open Inversion.Index
variable {P S} (D : DualVariety P S)
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral DualVariety.groupW

theorem rr_from_principal (idx : SymmetricIndex X)
    (sq : ∀ [IsProper (X ⊗ X).hom] [AlgebraicGeometry.IsIntegral (X ⊗ X).left],
      HasAmple (X ⊗ X) → SymmetricIndex (X ⊗ X))
    (deg : dilation X) (comp : hasComplements (X ⊗ X))
    (h : A) (pr : (invariants k).principal (X := X) (P.rep h))
    (fixed : P.pullClass P (inverseMap X) h = h) (unit : chi P h ^ 2 = 1) :
    ampleRR D := by
  have : IsProper (X ⊗ X).hom := by rw [Over.tensorObj_hom]; infer_instance
  have := integral_square (X := X)
  have := PrimeProduct.commutes (X ⊗ X) 2
  obtain ⟨M,_,R,⟨T⟩⟩ := LineHom.picardGroupFunctor.varieties (poincare_proved k) (X ⊗ X)
  obtain ⟨F⟩ := PicardDual.hasDual_proved R T
  have amp := ample_square P R h pr.1
  have scale (g : X ⟶ X) (hg : IsMonHom g) :
      chi R (R.pullClass R (secondMap g).left (crossClass P R h)) =
        (FiniteDegree.degree g.left : ℤ) * chi R (crossClass P R h) := by
    have : IsMonHom (secondMap g) := by
      apply hom_of_origin
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc,secondMap,CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc,secondMap,CartesianMonoidalCategory.lift_snd,← Category.assoc,one_comp,one_comp]
    rw [scale_self F (sq amp) amp (square_dilation deg) comp,second_degree]
  intro a am
  obtain ⟨b,f,sym,am'⟩ := symmetric_choice D a
  have eq := rr_from_cross R D idx h pr fixed unit scale _ (am' am) sym
  rw [polar_fixed_add D a b f,add_comm a,chi_fixed D ⟨_,am⟩ _ b f] at eq
  exact eq

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.rr_from_principal
