import ACSP.LineHomPresheaf

/-! # Gluing the images of a section under compatible local morphisms -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineHom

open LineAtlas

theorem cover_inter (h : U ≤ ⨆ i, W i) : U ≤ ⨆ i, U ⊓ W i := by
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (h hx)
  exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩

theorem equal_on_cover (h : U ≤ ⨆ i, W i) {x y : Γ(N,U)}
    (e : ∀ (i : ι) (V : X.Opens) (a : V ≤ U), V ≤ W i → LocalFrameMap.res N a x = LocalFrameMap.res N a y) :
    x = y := by
  let F : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  exact F.eq_of_locally_eq' (fun i => U ⊓ W i) U (fun _ => homOfLE inf_le_left)
    (cover_inter h) x y (fun i => e i _ inf_le_left inf_le_right)

variable (s : ∀ i, Sec M N (W i))
def Compatible : Prop :=
  ∀ i j, restrict (inf_le_left : W i ⊓ W j ≤ _) (s i) = restrict inf_le_right (s j)

variable (hs : Compatible s)

include hs in
theorem agree (i j : ι) (a : V ≤ W i) (b : V ≤ W j) (x : Γ(M,V)) :
    (s i).val ⟨V,a⟩ x = (s j).val ⟨V,b⟩ x :=
  congrArg (fun t : Sec M N (W i ⊓ W j) => t.val ⟨V,le_inf a b⟩ x) (hs i j)

include hs in
theorem glue_values (h : U ≤ ⨆ i, W i) (x : Γ(M,U)) :
    ∃ y : Γ(N,U), ∀ (i : ι) (V : X.Opens) (a : V ≤ U) (b : V ≤ W i),
      LocalFrameMap.res N a y = (s i).val ⟨V,b⟩ (LocalFrameMap.res M a x) := by
  let F : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  let t (i : ι) := (s i).val ⟨U ⊓ W i,inf_le_right⟩ (LocalFrameMap.res M inf_le_left x)
  have e (i j : ι) : LocalFrameMap.res N (inf_le_left : (U ⊓ W i) ⊓ (U ⊓ W j) ≤ _) (t i) =
      LocalFrameMap.res N inf_le_right (t j) := by
    unfold t
    rw [restrict_compatible,restrict_compatible,restrict_twice,restrict_twice]
    exact agree s hs i j _ _ _
  obtain ⟨y,hy⟩ := (F.existsUnique_gluing' (fun i => U ⊓ W i) U
    (fun _ => homOfLE inf_le_left) (cover_inter h) t e).exists
  refine ⟨y,?_⟩
  intro i V a b
  have d : LocalFrameMap.res N (inf_le_left : U ⊓ W i ≤ U) y = t i := hy i
  have r := congrArg (LocalFrameMap.res N (le_inf a b)) d
  unfold t at r
  rw [restrict_twice,restrict_compatible,restrict_twice] at r
  exact r

def glued (hs : Compatible s) (h : U ≤ ⨆ i, W i) (x : Γ(M,U)) : Γ(N,U) :=
  (glue_values s hs h x).choose

theorem glued_at (h : U ≤ ⨆ i, W i) (x : Γ(M,U)) (i : ι) (a : V ≤ U) (b : V ≤ W i) :
    LocalFrameMap.res N a (glued s hs h x) = (s i).val ⟨V,b⟩ (LocalFrameMap.res M a x) :=
  (glue_values s hs h x).choose_spec i V a b

end LineHom
end
end ACSP.Inversion.ProjectivePair.Cech
