import ACSP.PicardSlices

/-! # Descending slices through odd multiplication -/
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

variable (P : PicardSystem X.left A) (S : PicardProducts X)
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)

variable [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [CharP k 2]

theorem descend_odd (d : G → A) {n : ℕ} (odd : Odd n) (et : oddEtale X)
    (sur : ∀ x : G, ∃ y, n • y = x)
    (h : (fun x : G => d (n • x)) ∈ slices v P S) : d ∈ slices v P S := by
  obtain ⟨b,hb⟩ := h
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
  obtain ⟨c,hc⟩ := S.universal.descend_slices P S.double m onto
    (fun a => d (v.symm a).toAdd) b (by
      intro y
      obtain ⟨x,rfl⟩ := v.surjective y
      change _ = d (v.symm (v (.ofAdd x.toAdd) ≫ m)).toAdd
      rw [act,v.symm_apply_apply]
      exact hb x.toAdd)
  refine ⟨c,fun x => ?_⟩
  have eq := hc (v (.ofAdd x))
  rw [v.symm_apply_apply] at eq
  exact eq

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
