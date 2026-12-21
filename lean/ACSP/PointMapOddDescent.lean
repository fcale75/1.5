import ACSP.PicardPointMaps

/-! # Descending a map through odd multiplication -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k G A B Y : Type} [Field k] [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup Y] {X E : Over (Spec (CommRingCat.of k))} [GrpObj X]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 2200000
attribute [local instance] PicardProducts.c PicardProducts.a
variable [GrpObj E]
    (v : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (u : Multiplicative Y ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))

variable [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [CharP k 2] [IsProper E.hom]

theorem pointMaps_odd (d : G → Y) {n : ℕ} (odd : Odd n) (et : oddEtale X)
    (sur : ∀ x : G, ∃ y, n • y = x)
    (h : (fun x : G => d (n • x)) ∈ pointMaps v u) : d ∈ pointMaps v u := by
  obtain ⟨f,hf⟩ := h
  have := SquareZero.comm_of_points v
  let m := (𝟙 X)^n
  have : IsMonHom m := power_hom n
  have : Etale m.left := et n odd
  have act (x : G) : v (.ofAdd x) ≫ m = v (.ofAdd (n • x)) := by
    rw [ofAdd_nsmul,map_pow]
    unfold m
    rw [comp_pow,Category.comp_id]
  have onto : Function.Surjective (onPoints m) := by
    intro y
    obtain ⟨x,rfl⟩ := v.surjective y
    obtain ⟨z,hz⟩ := sur x.toAdd
    exact ⟨v (.ofAdd z),(act z).trans (by rw [hz]; rfl)⟩
  have : Surjective m.left := proper_surjective m onto
  have : IsProper m.left := over_proper m
  have rigid : translationFibres m := by
    intro x y eq a
    rw [mul_comp,mul_comp,eq]
  have formula (x : pt ⟶ X) : x ≫ f = u (.ofAdd (d (v.symm (x ≫ m)).toAdd)) := by
    obtain ⟨z,rfl⟩ := v.surjective x
    change v (.ofAdd z.toAdd) ≫ f = u (.ofAdd (d (v.symm (v (.ofAdd z.toAdd) ≫ m)).toAdd))
    rw [act,v.symm_apply_apply]
    exact hf z.toAdd
  have fixed (a : deckSubgroup m) : rightTranslate a.val ≫ f = f := by
    apply proper_ext
    intro x
    rw [← Category.assoc,formula,formula x,Category.assoc,
      show rightTranslate a.val ≫ m = m from a.property]
  obtain ⟨g,hg⟩ := (coverTranslations m rigid).descends f.left
    (fun a => congrArg Over.Hom.left (fixed a))
  have w : g ≫ E.hom = X.hom := by
    apply (cancel_epi m.left).mp
    rw [← Category.assoc,hg,Over.w,Over.w]
  let t : X ⟶ E := Over.homMk g w
  have eq : m ≫ t = f := by ext1; exact hg
  refine ⟨t,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := sur x
  rw [← act,Category.assoc,eq]
  exact hf z

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
