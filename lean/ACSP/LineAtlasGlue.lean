import ACSP.LineFrameTensorBasis

/-! # Gluing sections specified on all opens in a trivializing cover -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineAtlas

def Covers (W : ι → X.Opens) : Prop := ∀ x : X, ∃ i, x ∈ W i

theorem Covers.sub (cov : Covers W) (U : X.Opens) : U ≤ ⨆ i, U ⊓ W i := by
  intro x hx
  obtain ⟨i,h⟩ := cov x
  exact Opens.mem_iSup.mpr ⟨i,hx,h⟩

theorem ext (cov : Covers W) {x y : Γ(M,U)}
    (eq : ∀ (i : ι) (V : X.Opens) (h : V ≤ U), V ≤ W i → LocalFrameMap.res M h x = LocalFrameMap.res M h y) :
    x = y := by
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  exact F.eq_of_locally_eq' (fun i => U ⊓ W i) U (fun _ => homOfLE inf_le_left)
    (cov.sub U) x y (fun i => eq i _ inf_le_left inf_le_right)

theorem restrict_twice (a : V ≤ U) (b : T ≤ V) (x : Γ(M,U)) :
    LocalFrameMap.res M b (LocalFrameMap.res M a x) = LocalFrameMap.res M (b.trans a) x := by
  unfold LocalFrameMap.res
  rw [SectionProduct.restrict_twice]

theorem restrict_id (x : Γ(M,U)) : LocalFrameMap.res M le_rfl x = x := by
  change M.presheaf.map (𝟙 (.op U)) x = x
  rw [M.presheaf.map_id]
  rfl

theorem assemble (cov : Covers W)
    (s : ∀ (i : ι) (V : X.Opens), V ≤ U → V ≤ W i → Γ(M,V))
    (compat : ∀ i j V h a b, s i V h a = s j V h b)
    (rest : ∀ i V h a T (b : T ≤ V), LocalFrameMap.res M b (s i V h a) =
      s i T (b.trans h) (b.trans a)) :
    ∃ y : Γ(M,U), ∀ i V h a, LocalFrameMap.res M h y = s i V h a := by
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  let t (i : ι) := s i (U ⊓ W i) inf_le_left inf_le_right
  have eq (i j : ι) : LocalFrameMap.res M (inf_le_left : (U ⊓ W i) ⊓ (U ⊓ W j) ≤ _) (t i) =
      LocalFrameMap.res M inf_le_right (t j) := by
    unfold t
    rw [rest,rest]
    exact compat i j _ _ _ _
  obtain ⟨y,hy⟩ := (F.existsUnique_gluing' (fun i => U ⊓ W i) U
    (fun _ => homOfLE inf_le_left) (cov.sub U) t eq).exists
  refine ⟨y,?_⟩
  intro i V h a
  have e : LocalFrameMap.res M (inf_le_left : U ⊓ W i ≤ U) y = t i := hy i
  have r := congrArg (LocalFrameMap.res M (le_inf h a)) e
  unfold t at r
  rw [restrict_twice,rest] at r
  exact r

end LineAtlas
end
end ACSP.Inversion.ProjectivePair.Cech
