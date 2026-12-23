import ACSP.DihedralSwapDegree

/-! # Riemann–Roch and the first cohomology of a product -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {E X : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj X]
    {I : Type} [Fintype I] (p : I → (X ⟶ E)) [∀ i, IsMonHom (p i)]
variable [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left] [IsCommMonObj E]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {D : AbelianInvariants k} (law : AbelianLaws D) (one : D.dim E = 1)
    (prod : IsLimit (Fan.mk (f := fun _ : I => E) X p))
    {C : Type} [AddCommGroup C] (Q : PicardSystem X.left C)
attribute [local instance] PrincipalRR.hom

include prod law one in
theorem permutation_euler {h : C} (principal : D.principal (X := X) (Q.rep h))
    (a : C) (s : I → I) (inv : Function.Involutive s) (n : ℕ)
    (coords : ∀ f : X ⟶ X, relativePolarization Q h a f → ∀ i, f ≫ p i = p (s i) ^ n) :
    coherentEuler X.hom (D.dim X) (Q.rep a) ^ 2 = ((n : ℤ)^Fintype.card I)^2 := by
  obtain ⟨R⟩ := (law.index X).rr Q h principal
  rw [R.rr]
  exact permutation_degree p (law.power one p prod) s inv n (R.polar a)
    (coords _ (R.translation a))

include prod law one in
theorem permutation_index [Nonempty I] {h : C} (principal : D.principal (X := X) (Q.rep h))
    (a : C) (s : I → I) (inv : Function.Involutive s) (n : ℕ) (pos : 0 < n)
    (coords : ∀ f : X ⟶ X, relativePolarization Q h a f → ∀ i, f ≫ p i = p (s i) ^ n)
    (nz : Nontrivial (sheafGroup X.hom (Q.rep a) 1)) :
    dimension X.hom (Q.rep a) 1 = n ^ Fintype.card I ∧
      ∀ i : ℕ, i ≠ 1 → Subsingleton (sheafCohomology (Q.rep a) i) := by
  have e := permutation_euler p law one prod Q principal a s inv n coords
  have ne : coherentEuler X.hom (D.dim X) (Q.rep a) ≠ 0 := by
    intro eq
    rw [eq,zero_pow (by decide : 2 ≠ 0)] at e
    exact (by positivity : ((n:ℤ)^Fintype.card I)^2 ≠ 0) e.symm
  have dx : 0 < D.dim X := by
    rw [(law.products p prod).dimension,one,Nat.mul_one]
    exact Fintype.card_pos
  refine ⟨?_,first_concentration Q (law.index X) principal a ne nz⟩
  rw [euler_from_first Q (law.index X) principal a dx ne nz,neg_sq] at e
  exact_mod_cast (sq_eq_sq₀ (by positivity) (by positivity)).mp e

end
end ACSP.Arithmetic.Dihedral
