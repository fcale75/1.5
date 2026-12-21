import ACSP.ChartRestriction

/-! # Gluing two trivializations by an invertible function on their overlap -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {U V W : X.Opens} {L : X.Modules}
set_option maxHeartbeats 1800000

namespace TwoCharts

theorem transfer (p : L ⟶ chart U)
    (bij : ∀ W : X.Opens, W ≤ U → Function.Bijective (p.app W)) (a : Γ(L,U))
    (val : p.app U a = frame U) : LocalFrameMap.FrameOn L U a := by
  intro W h
  apply (Function.Bijective.of_comp_iff' (bij W h) _).mp
  have eq : p.app W ∘ (fun c : Γ(X,W) => c • LocalFrameMap.res L h a) =
      fun c : Γ(X,W) => c • LocalFrameMap.res (chart U) h (frame U) := by
    funext c
    simp only [Function.comp_apply, Scheme.Modules.Hom.app_smul]
    rw [LocalFrameMap.naturality p h a,val]
  rw [eq]
  exact frame_on U W h

theorem glue {t : Γ(X,U ⊓ V)} (ht : IsUnit t) :
    ∃ (M : X.Modules) (a : Γ(M,U)) (b : Γ(M,V)),
      LocalFrameMap.FrameOn M U a ∧ LocalFrameMap.FrameOn M V b ∧
      LocalFrameMap.res M (inf_le_left : U ⊓ V ≤ U) a =
        t • LocalFrameMap.res M (inf_le_right : U ⊓ V ≤ V) b := by
  let i : U ⊓ V ≤ U := inf_le_left
  let j : U ⊓ V ≤ V := inf_le_right
  let f := arrow i t
  let g := arrow j 1
  let p := pullback.fst f g
  let q := pullback.snd f g
  have bp : ∀ W : X.Opens, W ≤ U → Function.Bijective (p.app W) :=
    fun W h => fst_bijective f g (arrow_bijective j isUnit_one
      (le_inf (inf_le_left.trans h) inf_le_right))
  have bq : ∀ W : X.Opens, W ≤ V → Function.Bijective (q.app W) :=
    fun W h => snd_bijective f g (arrow_bijective i ht
      (le_inf inf_le_right (inf_le_left.trans h)))
  obtain ⟨a,ha⟩ := (bp U le_rfl).surjective (frame U)
  obtain ⟨b,hb⟩ := (bq V le_rfl).surjective (frame V)
  refine ⟨pullback f g,a,b,transfer p bp a ha,transfer q bq b hb,?_⟩
  apply (bq _ j).injective
  apply (arrow_inside j isUnit_one le_rfl).injective
  have cond (x : Γ(pullback f g,U ⊓ V)) :
      g.app _ (q.app _ x) = f.app _ (p.app _ x) := by
    exact congrArg (fun (r : pullback f g ⟶ chart (U ⊓ V)) => r.app (U ⊓ V) x)
      (pullback.condition (f := f) (g := g)).symm
  change g.app _ (q.app _ (LocalFrameMap.res _ i a)) =
    g.app _ (q.app _ (t • LocalFrameMap.res _ j b))
  rw [cond, LocalFrameMap.naturality p i a, ha, Scheme.Modules.Hom.app_smul,
    LocalFrameMap.naturality q j b,hb,Scheme.Modules.Hom.app_smul]
  unfold f g
  rw [arrow_frame,arrow_frame,one_smul]

end TwoCharts
end
end ACSP.Inversion.ProjectivePair.Cech
