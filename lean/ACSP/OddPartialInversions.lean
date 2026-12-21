import ACSP.GroupSchemeOrigin
import ACSP.OddPointDetection

/-! # Restriction of the two partial inversions to the complementary factor -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj
noncomputable section
variable {k G : Type} [Field k] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]

theorem inverse_times (j : OddIndex) :
    inverseMap Y ≫ times Y j = times Y j ≫ inverseMap Y := by
  have t : (𝟙 Y)⁻¹ ≫ (𝟙 Y)^j.n = ((𝟙 Y)^j.n) ≫ (𝟙 Y)⁻¹ := by
    rw [comp_pow,Category.comp_id,GrpObj.comp_inv,Category.comp_id,inv_pow]
  exact congrArg (fun h : Y ⟶ Y => h.left) t

variable [IsProper X.hom] [IsReduced X.left] [IsAlgClosed k]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (i : Y ⟶ X) [IsMonHom i] (p : X ⟶ Y) (split : i ≫ p = 𝟙 Y)
    (e : AddMonoid.End G) (idem : ∀ z, e (e z) = e z)
    (proj : ∀ z, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z)))

include split idem proj in
omit [GrpObj Y] [IsMonHom i] in
theorem fixes_factor (a : X ⟶ X)
    (act : ∀ z, u (.ofAdd z) ≫ a = u (.ofAdd (z - (e z + e z)))) :
    i.left ≫ a.left = i.left := by
  have t : (p ≫ i) ≫ a = p ≫ i := by
    ext1
    apply detect u
    intro z
    rw [← Category.assoc,proj,act,map_sub e,idem,sub_self,zero_add,sub_zero]
  have h := congrArg (fun d => i ≫ d) t
  rw [← Category.assoc,← Category.assoc,split,Category.id_comp] at h
  exact congrArg (fun d : Y ⟶ X => d.left) h

include split idem proj in
theorem inverts_factor (a : X ⟶ X)
    (act : ∀ z, u (.ofAdd z) ≫ a = u (.ofAdd ((e z + e z) - z))) :
    i.left ≫ a.left = inverseMap Y ≫ i.left := by
  have t : (p ≫ i) ≫ a = (p ≫ i)⁻¹ := by
    ext1
    apply detect u
    intro z
    rw [← Category.assoc,proj,act,map_sub e,idem,sub_self,zero_add,zero_sub,
      GrpObj.comp_inv,proj,ofAdd_neg,map_inv]
  have h := congrArg (fun d => i ≫ d) t
  rw [← Category.assoc,GrpObj.comp_inv,← Category.assoc,split,Category.id_comp] at h
  have r : i ≫ a = (𝟙 Y)⁻¹ ≫ i := by rw [GrpObj.inv_comp,Category.id_comp]; exact h
  exact congrArg (fun d : Y ⟶ X => d.left) r

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
