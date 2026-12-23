import ACSP.OrbitGlue

/-! # The glued morphism is a finite étale cover, with the prescribed orbits -/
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

variable (cover : ∀ y : Y.left, ∃ U : D.Chart, y ∈ U.val)

set_option backward.isDefEq.respectTransparency false in
theorem global_cover :
    IsFinite (D.globalMap cover) ∧ Etale (D.globalMap cover) ∧ Surjective (D.globalMap cover) := by
  let C := Scheme.IsLocallyDirected.openCover D.diagram
  have local_cover (U : D.Chart) :
      IsFinite (pullback.snd (D.globalMap cover) (D.embed U)) ∧
      Etale (pullback.snd (D.globalMap cover) (D.embed U)) ∧
      Surjective (pullback.snd (D.globalMap cover) (D.embed U)) := by
    rw [← (D.chart_square cover U).flip.isoPullback_inv_snd]
    exact ⟨inferInstance,inferInstance,inferInstance⟩
  exact ⟨IsZariskiLocalAtTarget.of_openCover (f := D.globalMap cover) (P := @IsFinite) C (fun U => (local_cover U).1),
    IsZariskiLocalAtTarget.of_openCover (f := D.globalMap cover) (P := @Etale) C (fun U => (local_cover U).2.1),
    IsZariskiLocalAtTarget.of_openCover (f := D.globalMap cover) (P := @Surjective) C (fun U => (local_cover U).2.2)⟩

theorem global_invariant (g : G) :
    (D.d g).left ≫ D.globalMap cover = D.globalMap cover := by
  apply (D.sourceCover cover).hom_ext
  intro U
  change D.Chart at U
  change U.val.ι ≫ (D.d g).left ≫ _ = U.val.ι ≫ _
  have e : (D.act U g).left ≫ U.val.ι = U.val.ι ≫ (D.d g).left :=
    congrArg Over.Hom.left (D.act_inc U g)
  have inv : (D.act U g).left ≫ D.proj U = D.proj U := (D.restricted U).invariant g
  rw [← Category.assoc,← e,Category.assoc,D.global_restrict]
  unfold localMap
  rw [← Category.assoc,inv]

theorem global_fiber {K : Type} [Field K] (x y : Spec (CommRingCat.of K) ⟶ Y.left)
    (eq : x ≫ D.globalMap cover = y ≫ D.globalMap cover) :
    ∃ g, x ≫ (D.d g).left = y := by
  let z := IsLocalRing.closedPoint K
  obtain ⟨U,hu⟩ := cover (x z)
  have h : Set.range x ⊆ Set.range U.val.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t z]
    exact hu
  let a := IsOpenImmersion.lift U.val.ι x h
  have ha : a ≫ U.val.ι = x := IsOpenImmersion.lift_fac ..
  have e : (a ≫ D.proj U) ≫ D.embed U = y ≫ D.globalMap cover := by
    rw [Category.assoc,← eq,← ha,Category.assoc,D.global_restrict]
  let sq := D.chart_square cover U
  let b := sq.lift (a ≫ D.proj U) y e
  have hb : b ≫ U.val.ι = y := sq.lift_snd _ _ _
  have he : a ≫ D.proj U = b ≫ D.proj U := (sq.lift_fst _ _ _).symm
  obtain ⟨g,hg⟩ := (D.restricted U).field_fiber a b he
  have eg : (D.act U g).left ≫ U.val.ι = U.val.ι ≫ (D.d g).left :=
    congrArg Over.Hom.left (D.act_inc U g)
  change a ≫ (D.act U g).left = b at hg
  exact ⟨g,by rw [← ha,Category.assoc,← eg,← Category.assoc,hg,hb]⟩

def global_deck : LocalFrameMap.Translations (D.globalMap cover) G where
  d g := (D.d g).left
  over := D.global_invariant cover
  one := congrArg Over.Hom.left D.one
  mul g h := congrArg Over.Hom.left (D.comp g h)
  transitive x y eq := D.global_fiber cover x y eq

end FreeRightAction
end
end ACSP.FreeAction
