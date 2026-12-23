import ACSP.DihedralGeometricDimension

/-! # The translation stabilizer of the power on geometric points -/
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
variable {D : AbelianInvariants k} (law : AbelianLaws D)
    (principal : D.principal (X := E) (R.rep a))

include prod S sep law principal in
theorem translation_iff (n : ℕ) (z : pt ⟶ X) :
    Q.pullClass Q (rightTranslate z).left (n • geometricLine p R Q a t) =
      n • geometricLine p R Q a t ↔ ∀ i, (z ≫ p i)^n = 1 := by
  have h : D.principal (X := X) (Q.rep (principalClass p R Q a)) :=
    (law.products p prod).principal R Q a principal
  obtain ⟨V⟩ := (law.index X).rr Q _ h
  let b := n • geometricLine p R Q a t
  have r := V.translation b
  rw [← polar_kernel p prod R Q S sep t n (V.polar b) r z]
  change Q.pullClass Q _ b = b ↔ _
  rw [← sub_eq_zero,r z]
  change changeAt Q (z ≫ V.polar b) (principalClass p R Q a) = 0 ↔ _
  constructor
  · intro e
    apply Fan.IsLimit.hom_ext prod
    intro i
    change (z ≫ V.polar b) ≫ p i = (1 : pt ⟶ X) ≫ p i
    rw [one_comp]
    apply sep
    have m := test_principal p prod R Q i (z ≫ V.polar b) a
    rw [axisTest,AddMonoidHom.comp_apply,e,map_zero,change_value] at m
    dsimp only
    rw [translate_one,Over.id_left,R.pull_id]
    exact sub_eq_zero.mp m.symm
  intro e
  rw [e,change_value,translate_one,Over.id_left,Q.pull_id,sub_self]

end
end ACSP.Arithmetic.Dihedral
