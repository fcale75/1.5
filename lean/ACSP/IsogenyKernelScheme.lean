import ACSP.EtalePointCoproduct
import ACSP.IsogenyDescent

/-! # The scheme fibre of a separable isogeny above the identity

The components are the prescribed points, with their original group law.
The coproduct statement concerns the entire scheme, including its
structure sheaf, so it also controls maps from nonreduced schemes.
-/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (f : Y ⟶ X) [IsMonHom f] [Etale f.left]
    {V : Type} [AddCommGroup V]
    (v : Multiplicative V ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    {G : AddSubgroup V} (ker : pointKernel f v = G)
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "o₀" => Over.Hom.left (1 : pt ⟶ X)
local notation "K₀" => pullback (Over.Hom.left f) o₀
set_option maxHeartbeats 1700000

include ker in
theorem kernel_scheme :
    ∃ s : G → (S ⟶ K₀),
      (∀ a, s a ≫ pullback.fst f.left o₀ = (v (.ofAdd a.val)).left) ∧
      (∀ a, s a ≫ pullback.snd f.left o₀ = 𝟙 S) ∧
      Nonempty (IsColimit (Cofan.mk (K₀) s)) := by
  let t (a : G) := v (.ofAdd a.val)
  have hk (a : G) : (t a).left ≫ f.left = 𝟙 S ≫ o₀ := by
    have ha : a.val ∈ pointKernel f v := by rw [ker]; exact a.property
    have h : t a ≫ f = 1 := ha
    rw [Category.id_comp]
    exact congrArg Over.Hom.left h
  let s (a : G) : S ⟶ K₀ := pullback.lift _ _ (hk a)
  have fst (a : G) : s a ≫ pullback.fst f.left o₀ = (t a).left :=
    pullback.lift_fst _ _ _
  have snd (a : G) : s a ≫ pullback.snd f.left o₀ = 𝟙 S :=
    pullback.lift_snd _ _ _
  refine ⟨s,fst,snd,etale_sections_coproduct (pullback.snd f.left o₀) s snd ?_ ?_⟩
  · intro a b eq
    apply Subtype.ext
    apply Multiplicative.ofAdd.injective
    apply v.injective
    ext1
    exact (fst a).symm.trans ((congrArg (fun z => z ≫ pullback.fst f.left o₀) eq).trans (fst b))
  · intro x hx
    have eq : (x ≫ pullback.fst f.left o₀) ≫ f.left = o₀ := by
      rw [Category.assoc,pullback.condition,← Category.assoc,hx,Category.id_comp]
    have over : (x ≫ pullback.fst f.left o₀) ≫ Y.hom = 𝟙 S := by
      rw [← Over.w f,← Category.assoc,eq,Over.w]
      rfl
    let y : pt ⟶ Y := Over.homMk _ over
    have hy : y ≫ f = 1 := by ext1; exact eq
    obtain ⟨b,hb⟩ := v.surjective y
    have mem : b.toAdd ∈ G := by
      rw [← ker]
      change v b ≫ f = 1
      rwa [hb]
    let a : G := ⟨b.toAdd,mem⟩
    refine ⟨a,pullback.hom_ext ?_ ?_⟩
    · exact (fst a).trans (congrArg Over.Hom.left hb)
    · exact (snd a).trans hx.symm

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
