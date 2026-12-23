import ACSP.DihedralSquareRetract

/-! # The polarization after subtracting the divisor z = 0 -/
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

def subtractZ (a : A) (t : pt ⟶ E) : C :=
  geometricLine p R Q a t - R.pullClass Q (p z₀).left a

include prod sep S in
theorem subtract_coords (f : X ⟶ X)
    (rel : relativePolarization Q (principalClass p R Q a) (subtractZ p R Q a t) f)
    (i : J) : f ≫ p i = if z₀ = i then p x₀ * (p z₀)⁻¹ else p (swap m i) := by
  apply proper_ext
  intro u
  have e : axisTest p prod R Q i u (subtractZ p R Q a t) =
      axisTest p prod R Q i (u ≫ f) (principalClass p R Q a) :=
    congrArg (Q.pullClass R (axis p prod i).left) (rel u)
  rw [subtractZ,map_sub,test_line p prod R Q S,test_coordinate,test_principal,
    Category.assoc] at e
  by_cases h : z₀ = i
  · subst i
    rw [ite_eq_left rfl,show swap m z₀ = x₀ by simp [swap]] at e
    rw [ite_eq_left rfl,comp_mul,GrpObj.comp_inv]
    have z := change_mul R S a (u ≫ p z₀) (u ≫ p z₀)⁻¹
    rw [mul_inv_cancel,change_value,translate_one,Over.id_left,R.pull_id,sub_self] at z
    have q : changeAt R (u ≫ f ≫ p z₀) a =
        changeAt R ((u ≫ p x₀) * (u ≫ p z₀)⁻¹) a := by
      rw [← e,change_mul R S,eq_neg_of_add_eq_zero_right z.symm,sub_eq_add_neg]
    exact sep (sub_left_injective q)
  rw [ite_eq_right h,sub_zero] at e
  rw [ite_eq_right h]
  exact sep (sub_left_injective e.symm)

end
end ACSP.Arithmetic.Dihedral
