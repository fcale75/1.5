import ACSP.OrbitTransition

/-! # Intersections in the diagram of affine quotients -/
namespace ACSP.FreeAction
open AlgebraicGeometry CategoryTheory Inversion.ProjectivePair.Cech
noncomputable section
variable {k G : Type} [Field k] [Group G]
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 S)
variable {Y : Over (Spec (CommRingCat.of k))}
set_option maxHeartbeats 1600000

namespace FreeRightAction
variable (D : FreeRightAction G Y)
variable [Finite G] {U V W : D.Chart}
open CategoryTheory.Limits

theorem transition_range (h : U ≤ V) (y : V.val.toScheme) :
    D.proj V y ∈ Set.range (D.transition h) ↔ V.val.ι y ∈ U.val := by
  change y ∈ D.proj V ⁻¹' Set.range (D.transition h) ↔ V.val.ι y ∈ (U.val : Set Y.left)
  rw [(D.transition_open h).2,← Scheme.Opens.range_ι,← D.incl_ι h]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,rfl⟩
  · rintro ⟨z,eq⟩
    exact ⟨z,V.val.ι.isOpenEmbedding.injective eq⟩

theorem transition_point (h : U ≤ V) (z : U.val.toScheme) :
    D.transition h (D.proj U z) = D.proj V (D.incl h z) :=
  congrArg (fun u : U.val.toScheme ⟶ D.target V => u z) (D.proj_transition h)

variable [Y.left.IsSeparated]

instance directed : (D.diagram ⋙ Scheme.forget).IsLocallyDirected where
  cond := by
    intro U V W f g a b e
    change D.transition (leOfHom f) a = D.transition (leOfHom g) b at e
    obtain ⟨y,hy⟩ := (D.proj W).surjective (D.transition (leOfHom f) a)
    have hu := (D.transition_range (leOfHom f) y).mp ⟨a,hy.symm⟩
    have hv := (D.transition_range (leOfHom g) y).mp ⟨b,(hy.trans e).symm⟩
    let L := D.meet U V
    have li : L ≤ U := show U.val ⊓ V.val ≤ U.val from inf_le_left
    have lj : L ≤ V := show U.val ⊓ V.val ≤ V.val from inf_le_right
    let z : L.val.toScheme := ⟨W.val.ι y,hu,hv⟩
    have aux (h : L ≤ W) : D.incl h z = y := by
      apply W.val.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply,D.incl_ι]
      rfl
    have result (l : L ⟶ W) : D.diagram.map l (D.proj L z) = D.proj W y := by
      change D.transition (leOfHom l) _ = _
      rw [D.transition_point,aux]
    refine ⟨L,homOfLE li,homOfLE lj,D.proj L z,?_,?_⟩
    · apply (D.diagram.map f).isOpenEmbedding.injective
      exact ((congrArg (fun u : D.diagram.obj L ⟶ D.diagram.obj W => u (D.proj L z))
        (D.diagram.map_comp (homOfLE li) f)).symm.trans (result _)).trans hy
    · apply (D.diagram.map g).isOpenEmbedding.injective
      exact ((congrArg (fun u : D.diagram.obj L ⟶ D.diagram.obj W => u (D.proj L z))
        (D.diagram.map_comp (homOfLE lj) g)).symm.trans (result _)).trans (hy.trans e)

abbrev glued : Scheme := colimit D.diagram

abbrev embed (U : D.Chart) : D.target U ⟶ D.glued := colimit.ι D.diagram U

theorem transition_embed (h : U ≤ V) : D.transition h ≫ D.embed V = D.embed U :=
  colimit.w D.diagram (homOfLE h)

end FreeRightAction
end
end ACSP.FreeAction
