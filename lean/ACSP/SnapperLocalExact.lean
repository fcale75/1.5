import ACSP.ModuleSheafExact
import ACSP.LocalFrameMap

namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

theorem mono_sections (a : M ⟶ N) [Mono a] (V : X.Opens) :
    Function.Injective (a.app V) := by
  let F := Scheme.Modules.toPresheaf X
  have h := (NatTrans.mono_iff_mono_app (F.map a)).mp (F.map_mono _) (.op V)
  exact (AddCommGrpCat.mono_iff_injective _).mp h

theorem epi_of_local (a : M ⟶ N)
    (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ ∀ W ≤ V, Function.Surjective (a.app W)) :
    Epi a := by
  choose v mem sur using h
  constructor
  intro Z b c eq
  apply Scheme.Modules.hom_ext
  intro U
  ext t
  let F : TopCat.Sheaf Ab X := ⟨Z.presheaf,Z.isSheaf⟩
  have cov : U ≤ ⨆ x, U ⊓ v x := fun x hx =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hx,mem x⟩
  apply F.eq_of_locally_eq' (fun x => U ⊓ v x) U (fun _ => homOfLE inf_le_left) cov
  intro x
  let i : U ⊓ v x ≤ U := inf_le_left
  change LocalFrameMap.res _ i (b.app U t) = LocalFrameMap.res _ i (c.app U t)
  rw [← LocalFrameMap.naturality,← LocalFrameMap.naturality]
  obtain ⟨s,hs⟩ := sur x _ inf_le_right (LocalFrameMap.res N i t)
  rw [← hs]
  exact congrArg (fun u : M ⟶ Z => u.app _ s) eq

theorem onto_kernel (a : M ⟶ N) (b : N ⟶ L) (z : a ≫ b = 0)
    (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ ∀ W ≤ V,
      Function.Exact (a.app W) (b.app W)) :
    Epi (kernel.lift b a z) := by
  apply epi_of_local
  intro x
  obtain ⟨V,hx,ex⟩ := h x
  refine ⟨V,hx,fun W hw y => ?_⟩
  have zy : b.app W ((kernel.ι b).app W y) = 0 := by
    change (kernel.ι b ≫ b).app W y = _
    rw [kernel.condition]
    rfl
  obtain ⟨t,ht⟩ := (ex W hw _).mp zy
  refine ⟨t,mono_sections (kernel.ι b) W ?_⟩
  change (kernel.lift b a z ≫ kernel.ι b).app W t = _
  rw [kernel.lift_ι]
  exact ht

end
end ACSP.Polarization.Snapper
