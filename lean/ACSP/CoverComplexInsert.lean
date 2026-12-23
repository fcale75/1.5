import ACSP.CoverComplexFaces
import ACSP.CechFlasqueExtension

namespace ACSP.Polarization.Finiteness.CoverComplex
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] {X : Scheme.{0}} {ι : Type} [DecidableEq ι]
    (p : X ⟶ Spec (CommRingCat.of k)) (W : ι → X.Opens) (M : X.Modules)

theorem insert_le {U : X.Opens} {J : Finset ι} {i : ι} (a : U ≤ patch W J) (b : U ≤ W i) :
    U ≤ patch W (insert i J) := by rw [patch_insert]; exact le_inf a b

theorem inserted_sum [CharP k 2] {n : ℕ} {x : family p W M} (h : x ∈ cycles p W M n)
    {J : Finset ι} (hj : J.card = n) {U : X.Opens} (a : U ≤ patch W J) {i : ι} (b : U ≤ W i) :
    (∑ j ∈ J, entry p W M x (insert i (J.erase j))
      (insert_le W (a.trans (patch_anti W (Finset.erase_subset j J))) b)) =
      entry p W M x J a := by
  by_cases mem : i ∈ J
  · rw [Finset.sum_eq_single_of_mem i mem]
    · exact entry_eq p W M x _ _ (Finset.insert_erase mem)
    intro j h' ne
    have m : i ∈ J.erase j := Finset.mem_erase.mpr ⟨ne.symm,mem⟩
    have bad : (insert i (J.erase j)).card ≠ n := by
      have := Finset.card_pos.mpr (show J.Nonempty from ⟨j,h'⟩)
      rw [Finset.insert_eq_of_mem m,Finset.card_erase_of_mem h']
      omega
    unfold entry
    rw [h.1 _ bad,map_zero]
  have e := (entry_diff p W M x _ (insert_le W a b)).symm
  have eq : entry p W M (diff p W M x) (insert i J) (insert_le W a b) = 0 := by
    rw [show diff p W M x = 0 from h.2,entry,Pi.zero_apply,map_zero]
  rw [eq,Finset.sum_insert mem] at e
  have t : entry p W M x ((insert i J).erase i)
      ((insert_le W a b).trans (patch_anti W (Finset.erase_subset i _))) = entry p W M x J a :=
    entry_eq p W M x _ _ (Finset.erase_insert mem)
  rw [t] at e
  apply add_left_cancel (a := entry p W M x J a)
  rw [Diagram.twice (k := k),← e]
  congr 1
  apply Finset.sum_congr rfl
  intro j m
  have ne : i ≠ j := fun a => mem (a.symm ▸ m)
  exact entry_eq p W M x _ _ (Finset.erase_insert_of_ne ne).symm

end
end ACSP.Polarization.Finiteness.CoverComplex
