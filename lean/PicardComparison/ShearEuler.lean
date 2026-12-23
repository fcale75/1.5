import SquareHomogeneity

/-! # Euler characteristic of the normalized bundle on the square

Write B for m*L - p₁*L - p₂*L. Shearing the first coordinate by n times
the second adds 2n p₂*L to B. Polynomiality gives the same Euler
characteristic after adding p₂*L just once. One more shear identifies
the result with the external product of L and its inverse.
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

open Additive

def shearIso (n : ℕ) :
    X ⊗ X ≅ X ⊗ X where
  hom := CartesianMonoidalCategory.lift (x*y^n) y
  inv := CartesianMonoidalCategory.lift (x*(y^n)⁻¹) y
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc,CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd,
        Category.id_comp,comp_mul,comp_pow,GrpObj.comp_inv]
    simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc,CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd,
        Category.id_comp,comp_mul,comp_pow]
    simp

def sumIso :
    X ⊗ X ≅ X ⊗ X where
  hom := CartesianMonoidalCategory.lift (x*y) x
  inv := CartesianMonoidalCategory.lift y (x*y⁻¹)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc,CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd,
        Category.id_comp,comp_mul,GrpObj.comp_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_inv]
    abel
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc,CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd,
        Category.id_comp,comp_mul]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_inv]
    abel

def crossClass (a : A) : B :=
  P.pullClass Q (x*y).left a - P.pullClass Q (x).left a - P.pullClass Q (y).left a

include S in
theorem shear_cross (a : A) (sym : P.pullClass P (inverseMap X) a = a) (n : ℕ) :
    Q.pullClass Q (shearIso (X := X) n).hom.left (crossClass P Q a) =
      (2*n) • P.pullClass Q (y).left a + crossClass P Q a := by
  let c := fun f : X ⊗ X ⟶ X => P.pullClass Q f.left a
  have cube : CubeLaw c :=
    ⟨P.at_one Q a,P.cube_law Q S.double S.triple
      (S.universal.faces P S.double S.triple) a⟩
  have s : c (y)⁻¹ = c y := by
    have h := congrArg (P.pullClass Q (y).left) sym
    rw [← P.pull_comp P Q,inverseMap,← Over.comp_left,GrpObj.comp_inv,Category.comp_id] at h
    exact h
  simp only [crossClass,map_sub,← P.pull_comp Q Q,← Over.comp_left,shearIso,
    comp_mul,CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd]
  change CubeLaw.mixed c (x*y^n) y = (2*n) • c y + CubeLaw.mixed c x y
  rw [cube.add_left,cube.power_left,cube.diagonal y s,Nat.mul_comm,← smul_smul,two_smul,add_comm]

variable [GrpObj (X ⊗ X)] [IsProper (X ⊗ X).hom] [AlgebraicGeometry.IsIntegral (X ⊗ X).left]
open Polynomial

omit [GrpObj X] [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
theorem every_other (amp : HasAmple (X ⊗ X)) (u v : B)
    (same : ∀ n : ℕ, chi Q ((2*n) • u + v) = chi Q v) : chi Q (u+v) = chi Q v := by
  obtain ⟨p,hp⟩ := euler_line (P := Q) amp u v
  have eq : p = C (chi Q v : ℝ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have inj : Function.Injective (fun n : ℕ => ((2*n:ℕ):ℝ)) := by
      intro a b h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.cast_injective (R := ℝ) h)
    refine (Set.infinite_range_of_injective inj).mono ?_
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_ofPred_eq,hp,same,eval_C]
  have e := hp 1
  rw [eq,eval_C,one_smul] at e
  exact Int.cast_injective (α := ℝ) e.symm

include S in
theorem chi_cross (a : A) (am : ample (P.rep a)) (sym : P.pullClass P (inverseMap X) a = a)
    (van : high_vanishing P a) :
    chi Q (crossClass P Q a) = chi P a * chi P (-a) := by
  have amp := ample_square P Q a am
  have eq := every_other Q amp (P.pullClass Q (y).left a) (crossClass P Q a)
    (fun n => by rw [← shear_cross P Q S a sym n,chi_automorphism])
  obtain ⟨d,high⟩ := Filter.eventually_atTop.1 van
  have ext := extend_product P Q ⟨_,am⟩ amp a (P.pullClass Q (x).left a) (P.pullClass Q (y).left a)
    (d := d) (fun n m hn hm => by
      rw [← map_nsmul,← map_nsmul]
      exact chi_product P Q x y (IsPullback.of_hasPullback X.hom X.hom) _ _
        (fun q => high n hn (q+1) (by omega)) (fun q => high m hm (q+1) (by omega))) 1 (-1)
  simp only [neg_smul,one_smul] at ext
  rw [← eq,← ext,← chi_automorphism Q (sumIso (X := X)) (P.pullClass Q (x).left a +
    -P.pullClass Q (y).left a)]
  simp only [crossClass,map_add,map_neg,← P.pull_comp Q Q,← Over.comp_left,sumIso,
    CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd]
  congr 1
  abel

end
end ACSP.Polarization.Snapper
