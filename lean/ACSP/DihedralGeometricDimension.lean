import ACSP.DihedralGeometricPolar

/-! # The dimension formula on the elliptic product -/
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
variable {D : AbelianInvariants k} (law : AbelianLaws D) (one : D.dim E = 1)
    (principal : D.principal (X := E) (R.rep a))

include prod sep S law one principal in
theorem geometric_dimension (n : ℕ) (pos : 0 < n)
    (nz : Nontrivial (sheafGroup X.hom (Q.rep (n • geometricLine p R Q a t)) 1)) :
    dimension X.hom (Q.rep (n • geometricLine p R Q a t)) 1 = n ^ (3+m) ∧
      ∀ i : ℕ, i ≠ 1 → Subsingleton (sheafCohomology (Q.rep (n • geometricLine p R Q a t)) i) := by
  have h : D.principal (X := X) (Q.rep (principalClass p R Q a)) :=
    (law.products p prod).principal R Q a principal
  have inv : Function.Involutive (swap m) := by
    intro i
    simp [swap]
  have eq := permutation_index p law one prod Q h _ (swap m) inv n pos
    (polar_coords p prod R Q S sep t n) nz
  simpa only [Fintype.card_sum,Fintype.card_fin] using eq

include prod sep S law one principal in
theorem compare_dimension {Y : Type} [AddCommGroup Y] [Module k Y] [Nontrivial Y]
    (n : ℕ) (pos : 0 < n) {b : C} (eq : b = geometricLine p R Q a t)
    (e : Y ≃ₗ[k] sheafGroup X.hom (Q.rep (n • b)) 1) :
    FiniteDimensional k Y ∧ Module.finrank k Y = n ^ (3+m) := by
  subst b
  have f := (law.index X).finite _ (Q.line (n • geometricLine p R Q a t)) 1
  have nz := e.symm.toEquiv.nontrivial
  refine ⟨Module.Finite.of_injective e.toLinearMap e.injective,?_⟩
  rw [e.finrank_eq]
  exact (geometric_dimension p prod R Q S sep t law one principal n pos nz).1

end
end ACSP.Arithmetic.Dihedral
