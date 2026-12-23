import ACSP.DihedralGeometricLine

/-! # The relative polarization on every tensor power of the line -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {E X : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj X]
    {m : ℕ} (p : (Fin 3 ⊕ Fin m) → (X ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : (Fin 3 ⊕ Fin m) => E) X p))
    {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (R : PicardSystem E.left A) (Q : PicardSystem X.left C)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
open Hermitian.Form.UnitPair
local notation "J" => Fin 3 ⊕ Fin m
local notation "x₀" => (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "y₀" => (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "z₀" => (Sum.inl (2 : Fin 3) : Fin 3 ⊕ Fin m)
variable [IsAlgClosed k] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    [GeometricallyIntegral E.hom] [IsCommMonObj E] (S : PicardProducts E)
variable [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {a : A} (sep : Function.Injective fun x => R.pullClass R (rightTranslate x).left a)
    (t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)

include prod sep S in
theorem polar_coords (n : ℕ) (f : X ⟶ X)
    (rel : relativePolarization Q (principalClass p R Q a) (n • geometricLine p R Q a t) f)
    (i : J) : f ≫ p i = p (swap m i) ^ n := by
  apply proper_ext
  intro z
  have e : axisTest p prod R Q i z (n • geometricLine p R Q a t) =
      axisTest p prod R Q i (z ≫ f) (principalClass p R Q a) :=
    congrArg (Q.pullClass R (axis p prod i).left) (rel z)
  rw [map_nsmul,test_line p prod R Q S,test_principal,← change_power R S,
    Category.assoc,← MonObj.comp_pow] at e
  exact sep (sub_left_injective e.symm)

include prod sep S in
theorem polar_kernel (n : ℕ) (f : X ⟶ X)
    (rel : relativePolarization Q (principalClass p R Q a) (n • geometricLine p R Q a t) f)
    (z : pt ⟶ X) : z ≫ f = 1 ↔ ∀ i, (z ≫ p i)^n = 1 := by
  have e (i : J) : (z ≫ f) ≫ p i = (z ≫ p (swap m i))^n := by
    rw [Category.assoc,polar_coords p prod R Q S sep t n f rel,MonObj.comp_pow]
  constructor
  · intro hz i
    obtain ⟨j,rfl⟩ := (swap m).surjective i
    rw [← e,hz,one_comp]
  intro h
  apply Fan.IsLimit.hom_ext prod
  intro i
  change (z ≫ f) ≫ p i = (1 : pt ⟶ X) ≫ p i
  rw [e,h,one_comp]

end
end ACSP.Arithmetic.Dihedral
