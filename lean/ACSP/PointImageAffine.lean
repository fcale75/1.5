import ACSP.PointImageGenerator

/-! # Surjectivity of evaluation on every affine open -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    {L : X.Modules} {U : X.Opens} {N : (Spec (CommRingCat.of k)).Modules}

set_option maxHeartbeats 800000

namespace PointImage


open CategoryTheory.Limits
variable (b : L ⟶ (pushforward z).obj N)
    (triv : k ≃ₗ[k] Sections p ((pushforward z).obj N) ⊤)

include triv in
theorem span (x : Sections p ((pushforward z).obj N) U) :
    ∃ a : k, x = a • restrict p _ (show U ≤ ⊤ from le_top) (triv 1) := by
  obtain ⟨w,hw⟩ := generated (IsLocalRing.closedPoint k) z N U x
  obtain ⟨c,rfl⟩ := triv.surjective w
  refine ⟨c,?_⟩
  rw [← _root_.map_smul,← _root_.map_smul,smul_eq_mul,mul_one]
  exact hw.symm

include triv in
theorem affine_surjective [Epi b] [AlgebraicGeometry.IsIntegral X]
    (free : LocalFrameMap.locallyFreeOne L) (aff : IsAffineOpen U) :
    Function.Surjective (b.app U) := by
  intro x
  by_cases mem : z (IsLocalRing.closedPoint k) ∈ U
  · obtain ⟨t,ht⟩ := LineExtension.generate free aff _ mem
    obtain ⟨a,ha⟩ := span triv (U := U) (b.app U t)
    obtain ⟨c,hc⟩ := span triv (U := U) x
    have nz : a ≠ 0 := by
      intro e
      exact nonzero b triv ht (ha.trans (by rw [e,zero_smul]))
    refine ⟨(c / a) • (show Sections p L U from t),?_⟩
    change onSections p b U ((c / a) • (show Sections p L U from t)) = x
    change onSections p b U t = _ at ha
    rw [_root_.map_smul,ha,smul_smul,div_mul_cancel₀ c nz,hc]
  exact ⟨0,(away (IsLocalRing.closedPoint k) N U mem).elim _ _⟩

theorem flasque (z : Spec (CommRingCat.of k) ⟶ X) (N : (Spec (CommRingCat.of k)).Modules) :
    TopCat.Presheaf.IsFlasque ((pushforward z).obj N).presheaf := by
  constructor
  intro V W i
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro x
  obtain ⟨y,rfl⟩ := generated (IsLocalRing.closedPoint k) z N W.unop x
  let M := (pushforward z).obj N
  refine ⟨M.presheaf.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op y,?_⟩
  change M.presheaf.map i (M.presheaf.map _ y) = M.presheaf.map _ y
  rw [← Functor.map_comp_apply]
  rfl

end PointImage

end
end ACSP.Inversion.ProjectivePair.Cech

