import ACSP.CechFlasqueExtension

/-! # Inserting a vertex on one open of the cover -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules)
    (D : Atlas X s o)

variable {n : ℕ} {W : X.Opens}

def entry (c : group p M D n) (J : Finset X) (a : W ≤ region D J) : Sections p M W :=
  restrict p M a (readAt p M D n J c)

theorem entry_eq (c : group p M D n) {J K : Finset X}
    (a : W ≤ region D J) (b : W ≤ region D K) (e : J = K) :
    entry p M D c J a = entry p M D c K b := by
  subst K
  rfl

theorem entry_val (c : group p M D n) (J : indices D n) (a : W ≤ region D J.val) :
    entry p M D c J.val a = restrict p M a (c J) := by
  rw [entry,readAt,dite_eq_left J.property]
  rfl

theorem entry_sum (b : group p M D n) (J : indices D (n+1)) (a : W ≤ region D J.val) :
    restrict p M a (d p M D n b J) =
      ∑ j ∈ J.val, entry p M D b (J.val.erase j)
        (a.trans (region_anti D (Finset.erase_subset j _))) := by
  rw [d_apply,map_sum]
  exact Finset.sum_congr rfl (fun j _ => restrict_trans _ _ _ _ _)

set_option maxHeartbeats 600000 in
theorem insert_cocycle [CharP k 2] (c : group p M D (n+1)) (hc : d p M D (n+1) c = 0)
    (J : indices D (n+1)) {i : X} (hi : i ∈ D.I) (a : W ≤ region D J.val) (b : W ≤ D.U i) :
    (∑ j ∈ J.val, entry p M D c (insert i (J.val.erase j))
      (region_insert_le D (a.trans (region_anti D (Finset.erase_subset j _))) b)) =
      restrict p M a (c J) := by
  by_cases mem : i ∈ J.val
  · rw [Finset.sum_eq_single_of_mem i mem]
    · exact (entry_eq p M D c _ a (Finset.insert_erase mem)).trans (entry_val p M D c J a)
    intro j hj ne
    have h : i ∈ J.val.erase j := Finset.mem_erase.mpr ⟨Ne.symm ne,mem⟩
    have bad : ¬ (insert i (J.val.erase j) ⊆ D.I ∧ (insert i (J.val.erase j)).card = n+1+1) := by
      rw [Finset.insert_eq_of_mem h,Finset.card_erase_of_mem hj,J.property.2]
      omega
    rw [entry,readAt,dite_eq_right bad]
    exact map_zero _
  let K : indices D (n+1+1) := ⟨insert i J.val,Finset.insert_subset_iff.mpr ⟨hi,J.property.1⟩,
    by rw [Finset.card_insert_of_notMem mem,J.property.2]⟩
  let w := region_insert_le D a b
  have zero := (entry_sum p M D c K w).symm
  rw [hc,Pi.zero_apply,map_zero] at zero
  dsimp only [K] at zero
  rw [Finset.sum_insert mem] at zero
  have e : entry p M D c ((insert i J.val).erase i)
      (w.trans (region_anti D (Finset.erase_subset i _))) = restrict p M a (c J) :=
    (entry_eq p M D c _ a (Finset.erase_insert mem)).trans (entry_val p M D c J a)
  rw [e] at zero
  apply add_left_cancel (a := restrict p M a (c J))
  rw [Cover.twice (k := k),← zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  apply entry_eq
  have ne : j ≠ i := fun h => mem (h ▸ hj)
  exact (Finset.erase_insert_of_ne ne.symm).symm

end
end ACSP.Inversion.ProjectivePair.Cech
