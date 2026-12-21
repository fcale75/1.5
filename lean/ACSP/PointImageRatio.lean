import ACSP.PointImageComposite
import ACSP.RigidBundleScalar
import ACSP.PointImageFrame

/-! # Comparing two trivializations of a fiber -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    {L : X.Modules} {U : X.Opens} {N : (Spec (CommRingCat.of k)).Modules}

set_option maxHeartbeats 800000

namespace PointImage

variable (rat : z ≫ p = 𝟙 _)
variable {P : X.Modules} {f : X ⟶ X}

include rat in
theorem scalar_at_point (a : k) :
    z.app U (scalars p U a) = scalars (𝟙 (Spec (CommRingCat.of k))) (z ⁻¹ᵁ U) a := by
  rw [scalar_formula rat]
  unfold scalars
  rw [Scheme.Hom.id_appTop,Category.id_comp]
  rfl

include rat in
theorem scalar_across (d : L ⟶ (pushforward z).obj N) (c : k) :
    scalarMap p L c ≫ d = d ≫ (pushforward z).map (scalarMap (𝟙 _) N c) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change d.app U (scalars p U c • x) =
    scalars (𝟙 _) (z ⁻¹ᵁ U) c • (show Γ(N,z ⁻¹ᵁ U) from d.app U x)
  refine (d.app_smul (scalars p U c) x).trans ?_
  rw [← scalar_at_point rat]
  rfl

theorem scalar_zero (p : X ⟶ Spec (CommRingCat.of k)) (L : X.Modules) :
    scalarMap p L 0 = 0 := by
  ext U x
  rw [Scheme.Modules.Hom.zero_app]
  change scalars p U 0 • x = 0
  rw [map_zero,zero_smul]

include rat in
theorem ratio (free : LocalFrameMap.locallyFreeOne N)
    (triv : k ≃ₗ[k] Sections p ((pushforward z).obj N) ⊤)
    (i j : (pullback z).obj L ≅ N) :
    ∃ c : kˣ, scalarMap p L c.val ≫ alongSection i = alongSection j := by
  have h : (𝟙 (Spec (CommRingCat.of k))) ≫ 𝟙 _ = 𝟙 _ := Category.id_comp _
  obtain ⟨c,hc⟩ := constant_endomorphism h free (i.inv ≫ j.hom)
  have nz : c ≠ 0 := by
    intro e
    rw [e,scalar_zero] at hc
    have he : 𝟙 N = 0 := by
      calc
        𝟙 N = (i.inv ≫ j.hom) ≫ (j.inv ≫ i.hom) := by simp
        _ = 0 := by rw [hc,CategoryTheory.Limits.zero_comp]
    have one := congrArg (fun m : N ⟶ N => m.app ⊤ (triv 1)) he
    rw [Scheme.Modules.Hom.zero_app] at one
    exact one_ne_zero (triv.injective ((show triv 1 = 0 from one).trans (map_zero _).symm))
  refine ⟨Units.mk0 c nz,?_⟩
  change scalarMap p L c ≫ alongSection i = _
  rw [scalar_across rat,← hc]
  unfold alongSection
  rw [← Adjunction.homEquiv_naturality_right,Iso.hom_inv_id_assoc]

end PointImage

end
end ACSP.Inversion.ProjectivePair.Cech

