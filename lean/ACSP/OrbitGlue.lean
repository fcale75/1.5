import ACSP.OrbitIntersection

/-! # Gluing the projection maps to a single morphism -/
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
variable [Y.left.IsSeparated]

instance open_embed (U : D.Chart) : IsOpenImmersion (D.embed U) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι D.diagram U))

abbrev localMap (U : D.Chart) : U.val.toScheme ⟶ D.glued := D.proj U ≫ D.embed U

theorem incl_localMap (h : U ≤ V) : D.incl h ≫ D.localMap V = D.localMap U := by
  unfold localMap
  rw [← Category.assoc,← D.proj_transition,Category.assoc,D.transition_embed]

theorem local_agree {Z : Scheme} (a : Z ⟶ U.val.toScheme) (b : Z ⟶ V.val.toScheme)
    (e : a ≫ U.val.ι = b ≫ V.val.ι) : a ≫ D.localMap U = b ≫ D.localMap V := by
  let L := D.meet U V
  have i : L ≤ U := show U.val ⊓ V.val ≤ U.val from inf_le_left
  have j : L ≤ V := show U.val ⊓ V.val ≤ V.val from inf_le_right
  have h : Set.range (a ≫ U.val.ι) ⊆ Set.range L.val.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    refine ⟨(a z).property,?_⟩
    rw [e]
    exact (b z).property
  let c := IsOpenImmersion.lift L.val.ι (a ≫ U.val.ι) h
  have hc : c ≫ L.val.ι = a ≫ U.val.ι := IsOpenImmersion.lift_fac ..
  have ha : a = c ≫ D.incl i := by
    rw [← cancel_mono U.val.ι,Category.assoc,D.incl_ι,hc]
  have hb : b = c ≫ D.incl j := by
    rw [← cancel_mono V.val.ι,Category.assoc,D.incl_ι,hc,e]
  rw [ha,hb,Category.assoc,Category.assoc,D.incl_localMap,D.incl_localMap]

variable (cover : ∀ y : Y.left, ∃ U : D.Chart, y ∈ U.val)

def sourceCover : Y.left.OpenCover :=
  Scheme.Cover.mkOfCovers D.Chart (fun U => U.val.toScheme) (fun U => U.val.ι)
    (fun y => by
      obtain ⟨U,h⟩ := cover y
      exact ⟨U,⟨y,h⟩,rfl⟩) (fun _ => inferInstance)

def globalMap : Y.left ⟶ D.glued :=
  (D.sourceCover cover).glueMorphisms D.localMap
    (fun _ _ => D.local_agree _ _ pullback.condition)

theorem global_restrict (U : D.Chart) :
    U.val.ι ≫ D.globalMap cover = D.localMap U :=
  (D.sourceCover cover).ι_glueMorphisms D.localMap _ U

theorem global_range (U : D.Chart) :
    D.globalMap cover ⁻¹' Set.range (D.embed U) = Set.range U.val.ι := by
  ext y
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨V,hV⟩ := cover y
    let z : V.val.toScheme := ⟨y,hV⟩
    have e : D.embed U x = D.embed V (D.proj V z) := by
      rw [hx,← Scheme.Hom.comp_apply]
      exact congrArg (fun f : V.val.toScheme ⟶ D.glued => f z) (D.global_restrict cover V)
    obtain ⟨L,i,j,t,_,ht⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff D.diagram).mp e
    have hL := (D.transition_range (leOfHom j) z).mp ⟨t,ht⟩
    rw [Scheme.Opens.range_ι]
    exact (show L.val ≤ U.val from leOfHom i) hL
  · rintro ⟨z,rfl⟩
    exact ⟨D.proj U z,congrArg (fun f : U.val.toScheme ⟶ D.glued => f z)
      (D.global_restrict cover U).symm⟩

theorem chart_square (U : D.Chart) :
    IsPullback (D.proj U) U.val.ι (D.embed U) (D.globalMap cover) :=
  IsOpenImmersion.isPullback _ _ _ _ (D.global_restrict cover U)
    (by ext y; exact Set.ext_iff.mp (D.global_range cover U) y)

end FreeRightAction
end
end ACSP.FreeAction
