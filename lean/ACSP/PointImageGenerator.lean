import ACSP.LineExtensionAffine

/-! # A section generating near the point maps to a nonzero value -/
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

theorem restrict_inj {V : X.Opens} (h : V ≤ U) (mem : z (IsLocalRing.closedPoint k) ∈ V) :
    Function.Injective (((pushforward z).obj N).presheaf.map (homOfLE h).op) := by
  have aux (V' U' : (Spec (CommRingCat.of k)).Opens) (l : V' ≤ U') (e : V' = ⊤) :
      Function.Injective (N.presheaf.map (homOfLE l).op) := by
    have g : V' = U' := le_antisymm l (le_top.trans e.ge)
    subst U'
    change Function.Injective (N.presheaf.map (𝟙 _))
    rw [N.presheaf.map_id]
    exact Function.injective_id
  exact aux _ _ (z.preimage_mono h) (preimage_top mem)

theorem zero_of_frame {t : Γ(L,U)} (gen : GeneratesNear L (z (IsLocalRing.closedPoint k)) t)
    (zero : b.app U t = 0) : b = 0 := by
  obtain ⟨V,h,hV,fr⟩ := gen
  apply Scheme.Modules.hom_ext
  intro W
  ext x
  rw [Scheme.Modules.Hom.zero_app]
  by_cases hw : z (IsLocalRing.closedPoint k) ∈ W
  · let a : W ⊓ V ≤ W := inf_le_left
    let c : W ⊓ V ≤ U := inf_le_right.trans h
    apply restrict_inj (N := N) a (show z (IsLocalRing.closedPoint k) ∈ W ⊓ V from ⟨hw,hV⟩)
    have ht : b.app (W ⊓ V) (LocalFrameMap.res L c t) = 0 := by
      rw [LocalFrameMap.naturality,zero,map_zero]
    obtain ⟨d,hd⟩ := (fr (W ⊓ V) inf_le_right).2 (LocalFrameMap.res L a x)
    change LocalFrameMap.res _ a (b.app W x) = LocalFrameMap.res _ a 0
    rw [← LocalFrameMap.naturality,← hd,b.app_smul,ht,smul_zero,map_zero]
  exact (away (IsLocalRing.closedPoint k) N W hw).elim _ _

include triv in
theorem nonzero [Epi b] {t : Γ(L,U)}
    (gen : GeneratesNear L (z (IsLocalRing.closedPoint k)) t) :
    b.app U t ≠ 0 := by
  intro h
  let M := (pushforward z).obj N
  have e : 𝟙 M = 0 := by
    apply (cancel_epi b).mp
    rw [zero_of_frame b gen h,zero_comp,zero_comp]
  have one := congrArg (fun r : M ⟶ M => r.app ⊤ (triv 1)) e
  rw [Scheme.Modules.Hom.zero_app] at one
  exact one_ne_zero (triv.injective ((show triv 1 = 0 from one).trans (map_zero _).symm))

end PointImage

end
end ACSP.Inversion.ProjectivePair.Cech

