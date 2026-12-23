import ACSP.CubicOriginPrincipal

/-! # The degree laws only need the polarization on the chosen cubic -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3400000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]

theorem Inputs.closed (laws : Inputs k) : principalClosed (invariants k) := by
  intro Z _ _ _ A B _ _ R Q H a pr j hj
  obtain ⟨C,c,⟨T⟩⟩ := LineHom.picardGroupFunctor.classes (Z ⨯ Z ⨯ Z).left
  let U : PicardProducts Z := ⟨B,C,Q,T,H⟩
  obtain ⟨L⟩ := laws.dual R U
  exact AbelianDual.principal_embedding R U (predicates k).isogenies L a pr j hj

omit [IsAlgClosed k] [CharP k 2] in
theorem Inputs.cover_law (laws : Inputs k)
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsIntegral Y.left] (f : X ⟶ Y) (fin : IsFinite f.left)
    (et : Etale f.left) (sur : Surjective f.left) : AbelianCoverLaw (invariants k) X Y f := by
  obtain ⟨amp,scale⟩ := laws.cover f fin et sur
  exact ⟨congrArg (fun a : WithBot ℕ∞ => (a.unbotD 0).toNat)
    (finite_dimension f.left),degree_pos f.left,amp,scale⟩

variable {E P : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsCommMonObj E] [GrpObj P]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    [IsProper P.hom] [AlgebraicGeometry.IsIntegral P.left]
    {A : Type} [AddCommGroup A] {J : Type} [Fintype J]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left A} (O : OriginClass u R) (T : PicardProducts E)

def power_degree (index : AbelianIndexLaw (invariants k) E) (hd : numericalDimension E = 1)
    (pr : (invariants k).principal (X := E) (R.rep O.base))
    (p : J → (P ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) P p)) : PowerDegree p where
  deg := (invariants k).degree
  id := (predicates k).isogenies.id P
  composite f g hf hg := (predicates k).isogenies.comp rfl rfl f hf g hg
  diagonal d f _ hf := by
    have : ∀ i, IsMonHom ((𝟙 E) ^ d i) := fun i => integer_multiplication_hom _
    have h := diagonal_degree p prod (fun i => (𝟙 E) ^ d i) f
      (fun i => by rw [hf,GrpObj.comp_zpow,Category.comp_id])
    change (degree f.left : ℤ) = _
    rw [h,Nat.cast_prod]
    have : GeometricallyIntegral E.hom := CurveDegree.group_integral
    have sep : Function.Injective (fun x => Arithmetic.Dihedral.changeAt R x O.base) := by
      intro x y eq
      obtain ⟨a,rfl⟩ := u.surjective x
      obtain ⟨b,rfl⟩ := u.surjective y
      exact congrArg (fun z => u (.ofAdd z)) (O.injective (show O.delta a.toAdd = O.delta b.toAdd from eq))
    exact Finset.prod_congr rfl fun i _ => CurveDegree.integer_degree R T O.base sep
      index pr hd (d i)

end
end ACSP.Polarization
