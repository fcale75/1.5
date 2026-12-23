import ACSP.AbelianProductLaws

/-! # Degree of a product of integer multiplications, including zero factors -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
variable {k : Type} [Field k] {E : Over (Spec (CommRingCat.of k))}
    [GrpObj E] [IsCommMonObj E]

theorem integer_multiplication_hom (n : ℤ) : IsMonHom ((𝟙 E)^n) := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast,zpow_natCast]
    exact power_hom m
  | negSucc m =>
    rw [zpow_negSucc,CategoryTheory.Hom.inv_def]
    have := power_hom (X := E) (m+1)
    infer_instance

variable {P : Over (Spec (CommRingCat.of k))} [GrpObj P]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    [IsProper P.hom] [AlgebraicGeometry.IsIntegral P.left]
    {D : AbelianInvariants k} {J : Type} [Fintype J]

def AbelianLaws.power (law : AbelianLaws D) (one : D.dim E = 1)
    (p : J → (P ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) P p)) : PowerDegree p where
  deg := D.degree
  id := law.degrees.id P
  composite f g hf hg := law.degrees.comp rfl rfl f hf g hg
  diagonal d f _ hf := by
    have : ∀ i, IsMonHom ((𝟙 E) ^ d i) := fun i => integer_multiplication_hom _
    have h := (law.products p prod).product (fun i => (𝟙 E) ^ d i) f
      (fun i => by rw [hf,GrpObj.comp_zpow,Category.comp_id])
    rw [h,Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ => law.curve E one (d i)

end
end ACSP.Inversion.ProjectivePair.Cech
