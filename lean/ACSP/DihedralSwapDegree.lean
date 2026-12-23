import ACSP.DihedralFirstIndex

/-! # Degree of a permutation followed by integer multiplication

Squaring makes the morphism diagonal. The degree calculation therefore
uses only the degree of integer multiplication on the curve.
-/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {E X : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj X]
    {I : Type} [Fintype I] (p : I → (X ⟶ E)) [∀ i, IsMonHom (p i)]

omit [GrpObj X] [Fintype I] [∀ i, IsMonHom (p i)] in
theorem permutation_square (s : I → I) (inv : Function.Involutive s)
    (n : ℕ) (f : X ⟶ X) (coords : ∀ i, f ≫ p i = p (s i) ^ n) (i : I) :
    (f ≫ f) ≫ p i = p i ^ ((n : ℤ)^2) := by
  rw [Category.assoc,coords,MonObj.comp_pow,coords,inv,← pow_mul,sq,← Nat.cast_mul,zpow_natCast]

omit [∀ i, IsMonHom (p i)] in
theorem permutation_degree (D : PowerDegree p) (s : I → I) (inv : Function.Involutive s)
    (n : ℕ) (f : X ⟶ X) [IsMonHom f] (coords : ∀ i, f ≫ p i = p (s i) ^ n) :
    (D.deg f : ℤ) = ((n : ℤ)^Fintype.card I)^2 := by
  have e := D.diagonal (fun _ => (n:ℤ)^2) (f ≫ f) (permutation_square p s inv n f coords)
  rw [D.composite,Nat.cast_mul,Finset.prod_const,Finset.card_univ] at e
  have b : (((n : ℤ)^2)^2)^Fintype.card I = (((n : ℤ)^Fintype.card I)^2)^2 := by
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul]
    ring
  rw [b,← sq] at e
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp e

end
end ACSP.Arithmetic.Dihedral
