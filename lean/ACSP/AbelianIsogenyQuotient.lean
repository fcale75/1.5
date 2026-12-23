import ACSP.IsogenyDescent
import ACSP.CubicPowerInputs

/-! # Quotients by finite subgroups of rational points

Only existence of the separable quotient is used. Translation supplies the affine opens.
See Milne, Abelian Varieties, I.8.10–12 (k algebraically closed).
The subgroup is a finite group of points, even in positive characteristic.
Neither descent of invariant maps nor lifting of rational points is assumed.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section

def separableQuotients (k : Type) [Field k] : Prop :=
  ∀ (Y : Over (Spec (CommRingCat.of k))) [GrpObj Y] [IsCommMonObj Y]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    (H : Subgroup (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)), Finite H →
    ∃ (Z : Over (Spec (CommRingCat.of k))) (_ : GrpObj Z) (_ : IsProper Z.hom)
      (_ : AlgebraicGeometry.IsIntegral Z.left) (f : Y ⟶ Z) (_ : IsMonHom f),
      Etale f.left ∧ Surjective f.left ∧ (onPoints f).ker = H

variable {k : Type} [Field k] [IsAlgClosed k]
set_option maxHeartbeats 1800000

theorem separableQuotients.affine (q : separableQuotients k) : affineQuotients k := by
  intro Y _ _ _ _ V _ v G fin
  let H := G.toSubgroup.map v.toMonoidHom
  have : Finite G := Set.finite_coe_iff.mpr fin
  have : Finite G.toSubgroup := inferInstanceAs (Finite (Multiplicative G))
  obtain ⟨Z,g,pr,i,f,m,et,sur,ker⟩ := q Y H (by
    exact Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp
      (inferInstance : Finite G.toSubgroup)).image v.toMonoidHom))
  have eq : pointKernel f v = G := by
    ext a
    change v (.ofAdd a) ∈ (onPoints f).ker ↔ a ∈ G
    rw [ker]
    constructor
    · rintro ⟨b,hb,h⟩
      have e : b = Multiplicative.ofAdd a := v.injective h
      rw [e] at hb
      exact hb
    · exact fun ha => ⟨.ofAdd a,ha,rfl⟩
  have := over_proper f
  refine ⟨Z,g,pr,i,f,m,lift_proper_point f,eq,?_,AffinePairs.groupScheme Z⟩
  rw [← eq]
  exact descend_kernel f v

end
end ACSP.Inversion.ProjectivePair.Cech
