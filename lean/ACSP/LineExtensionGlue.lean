import ACSP.LineExtensionLocal

/-! # Local extensions agreeing on a nonempty open glue on an integral scheme -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
variable {X : Scheme.{0}} {L : X.Modules} {U V W B : X.Opens}

set_option maxHeartbeats 800000

namespace LineExtension
open LocalFrameMap

variable [AlgebraicGeometry.IsIntegral X]

theorem determined {e : Γ(L,V)} (fr : LocalFrameMap.FrameOn L V e)
    (a : W ≤ V) (ne : (B : Set X).Nonempty) {x y : Γ(L,W)}
    (same : LocalFrameMap.res L (inf_le_left : W ⊓ B ≤ W) x =
      LocalFrameMap.res L (inf_le_left : W ⊓ B ≤ W) y) : x = y := by
  by_cases hw : (W : Set X).Nonempty
  · have wn : Nonempty ↥((W ⊓ B : X.Opens) : Set X) :=
      (nonempty_preirreducible_inter W.isOpen B.isOpen hw ne).to_subtype
    obtain ⟨c,rfl⟩ := (fr W a).2 x
    obtain ⟨d,rfl⟩ := (fr W a).2 y
    have eq : c = d := by
      apply map_injective_of_isIntegral X (homOfLE (inf_le_left : W ⊓ B ≤ W)) (H := wn)
      apply (fr (W ⊓ B) (inf_le_left.trans a)).1
      unfold LocalFrameMap.res at *
      rw [L.map_smul,L.map_smul,SectionProduct.restrict_twice] at same
      exact same
    rw [eq]
  have h : W = ⊥ := by
    apply le_bot_iff.mp
    exact fun x hx => (hw ⟨x,hx⟩).elim
  subst W
  exact (PointImage.bottom L).elim _ _

theorem glue {I : Type} (v : I → X.Opens) (a : ∀ i, v i ≤ U)
    (cov : U ≤ ⨆ i, v i) (frames : ∀ i, ∃ e : Γ(L,v i), LocalFrameMap.FrameOn L (v i) e)
    (h : B ≤ U) (ne : (B : Set X).Nonempty)
    (y : Γ(L,B)) (t : ∀ i, Γ(L,v i)) (agree : ∀ i, Agree (t i) y) :
    ∃ x : Γ(L,U), LocalFrameMap.res L h x = y := by
  let F : TopCat.Sheaf Ab X := ⟨L.presheaf,L.isSheaf⟩
  have compat (i j : I) :
      L.presheaf.map (homOfLE (inf_le_left : v i ⊓ v j ≤ v i)).op (t i) =
      L.presheaf.map (homOfLE (inf_le_right : v i ⊓ v j ≤ v j)).op (t j) := by
    obtain ⟨_,fr⟩ := frames i
    apply determined fr inf_le_left ne
    unfold LocalFrameMap.res
    rw [SectionProduct.restrict_twice,SectionProduct.restrict_twice]
    exact (agree i _ _ inf_le_right).trans (agree j _ _ inf_le_right).symm
  obtain ⟨x,hx⟩ := (F.existsUnique_gluing' v U (fun i => homOfLE (a i)) cov t compat).exists
  refine ⟨x,?_⟩
  have sub : B ≤ ⨆ i, B ⊓ v i := by
    intro z hz
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (cov (h hz))
    exact Opens.mem_iSup.mpr ⟨i,hz,hi⟩
  apply F.eq_of_locally_eq' (fun i => B ⊓ v i) B (fun i => homOfLE inf_le_left) sub
  intro i
  have e := agree i (B ⊓ v i) inf_le_right inf_le_left
  rw [← hx i] at e
  unfold LocalFrameMap.res at *
  rw [SectionProduct.restrict_twice] at e ⊢
  exact e

end LineExtension

end
end ACSP.Inversion.ProjectivePair.Cech

