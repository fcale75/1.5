import ACSP.ProjectiveThetaAction

/-! # Every point of the polarization kernel is fixed at the chosen level -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory MonObj
open ACSP.TwoLines.FiniteKernel KernelCoordinates ProjectivePair.Cech.OddCohomology
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left]
    {O G : Type} [Ring O] [AddCommGroup G]
    {u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    {ev : O →+* AddMonoid.End G} {f : O → (X ⟶ X)}

theorem KernelCoordinates.fixes_points (real : ∀ r, realizes u ev r (f r))
    (only : Subsingleton (D.R →ₐ[k] k)) {g : O}
    (level : ∃ a : O, g = 1 + (2^FiniteKernel.exponent k D.R : ℕ) • a)
    {A : Type} [CommRing A] [Algebra k A] (x : kernelPoints φ A) :
    x.val ≫ f g = x.val := by
  obtain ⟨t,rfl⟩ := (D.pointEquivalence A).surjective x
  let e := testAction u ev f real A
  apply Additive.ofMul.injective
  change e g (ProjectiveTheta.embedding D A t) = ProjectiveTheta.embedding D A t
  apply ThetaExtension.fixes_kernel (FiniteKernel.exponent k D.R) _ _ _
  · obtain ⟨a,ha⟩ := level
    exact ⟨e a,by rw [ha,map_add,map_one,map_nsmul]⟩
  exact FiniteKernel.killed (ProjectiveTheta.embedding D A) D.delta
    (fun a b => congrArg (fun s : kernelPoints φ A => Additive.ofMul s.val) (D.add_points a b))
    only _ (FiniteKernel.bound (k := k) (R := D.R)).2 t

end
end ACSP.Inversion
