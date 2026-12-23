import ACSP.DihedralTwistInverse

/-! # Nonzero Euler characteristic of the bundle twisted down by the hyperplane -/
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
    (pr : D.principal (X := E) (R.rep a))
attribute [local instance] PrincipalRR.hom

include prod S sep law pr in
theorem subtract_euler :
    coherentEuler X.hom (D.dim X) (Q.rep (subtractZ p R Q a t)) ≠ 0 := by
  obtain ⟨V⟩ := (law.index X).rr Q _ ((law.products p prod).principal R Q a pr)
  let b := subtractZ p R Q a t
  let f := V.polar b
  have iso : IsIso f := block_inverse p prod f
    (subtract_coords p prod R Q S sep t f (V.translation b))
  have hf : IsMonHom (asIso f).hom := V.hom b
  have e := law.degrees.comp (X := X) (Y := X) (Z := X) rfl rfl
    (asIso f).hom hf (asIso f).inv inferInstance
  rw [Iso.hom_inv_id,law.degrees.id] at e
  intro h
  have u := V.rr b
  change coherentEuler X.hom (D.dim X) (Q.rep b) ^ 2 = (D.degree (asIso f).hom : ℤ) at u
  change coherentEuler X.hom (D.dim X) (Q.rep b) = 0 at h
  rw [h,zero_pow (by decide : 2 ≠ 0)] at u
  have q : D.degree (asIso f).hom = 0 := by exact_mod_cast u.symm
  rw [q,zero_mul] at e
  exact one_ne_zero e

end
end ACSP.Arithmetic.Dihedral
