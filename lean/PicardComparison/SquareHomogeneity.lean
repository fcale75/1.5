import ProductEuler
import SquareGeometry
import HighVanishing
import SymmetricChoice

/-! # Homogeneity for acyclic high powers of a symmetric ample bundle

The exponent is left unspecified. Comparing sections under a finite map
will determine the coefficient without knowing the exponent.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
noncomputable section
set_option maxHeartbeats 2500000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left] {A : Type} [AddCommGroup A]
    (P : PicardSystem X.left A) (S : PicardProducts X)
local notation "π₁" => (CartesianMonoidalCategory.fst X X : X ⊗ X ⟶ X)
local notation "π₂" => (CartesianMonoidalCategory.snd X X : X ⊗ X ⟶ X)
attribute [local instance] PicardProducts.c PicardProducts.a

include S in
theorem symmetric_monomial (a : A) (am : ample (P.rep a))
    (sym : P.pullClass P (inverseMap X) a = a) (van : high_vanishing P a) :
    ∃ r : ℕ, ∀ n : ℕ, chi P (n • a) = chi P a * (n:ℤ)^r := by
  have := PrimeProduct.commutes X 2
  have : IsProper (X ⊗ X).hom := by rw [Over.tensorObj_hom]; infer_instance
  have := integral_square (X := X)
  obtain ⟨B,_,⟨Q⟩⟩ := LineHom.picardGroupFunctor.classes (X ⊗ X).left
  obtain ⟨d,high⟩ := Filter.eventually_atTop.1 van
  refine homogeneous_from_product P Q S ⟨_,am⟩ (ample_square P Q _ am) a sym
    (chi_automorphism Q (squareChange X)) (d := d) ?_
  intro n m hn hm
  rw [← map_nsmul,← map_nsmul]
  exact chi_product P Q π₁ π₂ (IsPullback.of_hasPullback X.hom X.hom)
    _ _ (fun q => high n hn (q+1) (by omega)) (fun q => high m hm (q+1) (by omega))

theorem source_monomial (D : DualVariety P S) (cx : ClassicalCohomology X)
    (a : A) (am : ample (P.rep a)) (nz : chi P a ≠ 0) :
    ∃ r : ℕ, ∀ n : ℕ, chi P (n • a) = chi P a * (n:ℤ)^r := by
  obtain ⟨b,h,sym,amp⟩ := symmetric_choice D a
  have e : chi P (a+b) = chi P a := by
    rw [add_comm,chi_fixed D ⟨_,am⟩ a b h]
  obtain ⟨r,hr⟩ := symmetric_monomial P S _ (amp am) sym
    (source_vanishing P cx _ (amp am) (e ▸ nz))
  refine ⟨r,fun n => ?_⟩
  have eq := hr n
  rw [nsmul_add,add_comm (n • a),chi_fixed D ⟨_,am⟩ _ _ (fun x => by rw [map_nsmul,h]),e] at eq
  exact eq

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.source_monomial
