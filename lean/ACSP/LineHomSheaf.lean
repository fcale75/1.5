import ACSP.LineHomGlue

/-! # The sheaf of homomorphisms of two modules on a scheme -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineHom

open LineAtlas
variable (s : ∀ i, Sec M N (W i)) (hs : Compatible s)

def gluedMap (hs : Compatible s) (h : U ≤ ⨆ i, W i) : Γ(M,U) →ₗ[Γ(X,U)] Γ(N,U) where
  toFun x := glued s hs h x
  map_add' x y := by
    apply equal_on_cover h
    intro i V a b
    rw [map_add,glued_at s hs h _ i a b,glued_at s hs h _ i a b,
      glued_at s hs h _ i a b,map_add,map_add]
  map_smul' r x := by
    apply equal_on_cover h
    intro i V a b
    change LocalFrameMap.res N a (glued s hs h (r • x)) = LocalFrameMap.res N a (r • glued s hs h x)
    rw [glued_at s hs h _ i a b]
    have e := glued_at s hs h x i a b
    unfold LocalFrameMap.res at e ⊢
    rw [N.map_smul,M.map_smul,e,map_smul]

def combine (hs : Compatible s) : Sec M N (⨆ i, W i) :=
  ⟨fun V => gluedMap s hs V.property,by
    intro V h T a x
    change LocalFrameMap.res N a (glued s hs h x) = glued s hs (a.trans h) (LocalFrameMap.res M a x)
    apply equal_on_cover (a.trans h)
    intro i R b c
    rw [restrict_twice,glued_at s hs h _ i _ c,glued_at s hs _ _ i b c,restrict_twice]⟩

theorem combine_at (i : ι) :
    restrict (le_iSup W i) (combine s hs) = s i := by
  apply section_ext
  intro V h
  ext x
  have d := glued_at s hs (h.trans (le_iSup W i)) x i le_rfl h
  rw [restrict_id,restrict_id] at d
  exact d

include hs in
theorem combine_unique (t : Sec M N (⨆ i, W i)) (e : ∀ i, restrict (le_iSup W i) t = s i) :
    t = combine s hs := by
  apply section_ext
  intro V h
  ext x
  apply equal_on_cover h
  intro i T a b
  change LocalFrameMap.res N a (t.val ⟨V,h⟩ x) = LocalFrameMap.res N a (glued s hs h x)
  rw [restrict_compatible,glued_at s hs h x i a b]
  exact congrArg (fun z : Sec M N (W i) => z.val ⟨T,b⟩ (LocalFrameMap.res M a x)) (e i)

theorem sheaf_condition (M N : X.Modules) :
    TopCat.Presheaf.IsSheaf (X := X) (presheaf M N).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι W s hs
  change ∀ i, Sec M N (W i) at s
  change Compatible s at hs
  exact ⟨combine s hs,combine_at s hs,combine_unique s hs⟩

def homBundle (M N : X.Modules) : X.Modules :=
  show SheafOfModules X.ringCatSheaf from ⟨presheaf M N,sheaf_condition M N⟩

end LineHom
end
end ACSP.Inversion.ProjectivePair.Cech
