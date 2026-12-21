import ACSP.DegreeOne

/-!
# Degree one along a decreasing sequence of compact open levels

The sequence need only have trivial intersection. Compactness gives
cofinality, so this applies to the usual principal subgroups without
any normality condition in the proof.
-/
namespace ACSP.Levels
open Kernel Module
open scoped Classical
noncomputable section
variable {K E Γ k : Type} [Group K] [Group E] [Group Γ] [Field k] [TopologicalSpace K]
    [TopologicalSpace E]

structure Chain (K : Type) [Group K] [TopologicalSpace K] where
  U : ℕ → OpenSubgroup K
  anti : Antitone U
  sep : ∀ x : K, x ≠ 1 → ∃ n, x ∉ U n

namespace Chain
variable (S : Chain K)

theorem cofinal [CompactSpace K] [IsTopologicalGroup K] (W : OpenSubgroup K) :
    ∃ n, S.U n ≤ W := by
  let B := fun n => (S.U n : Set K)ᶜ
  have dir : Monotone B := fun _ _ le => Set.compl_subset_compl.mpr (S.anti le)
  have cover : (W : Set K)ᶜ ⊆ ⋃ n, B n := by
    intro x hx
    obtain ⟨n,h⟩ := S.sep x (fun e => hx (e ▸ W.one_mem))
    exact Set.mem_iUnion.mpr ⟨n,h⟩
  obtain ⟨n,h⟩ := W.isOpen.isClosed_compl.isCompact.elim_directed_cover B
    (fun n => (S.U n).isClosed.isOpen_compl) cover dir.directed_le
  exact ⟨n,Set.compl_subset_compl.mp h⟩

variable (d : Γ →* E) (p : E →* K) (k : Type) [Field k]

abbrev F (n : ℕ) := At p k (OrderDual.toDual (S.U n))

def transition (n m : ℕ) (h : n ≤ m) : S.F p k n →ₗ[k] S.F p k m :=
  refineTo p k _ _ (S.anti h)

abbrev Classes (n : ℕ) := HOne d p k (OrderDual.toDual (S.U n))

def res (n m : ℕ) (h : n ≤ m) : S.Classes d p k n →ₗ[k] S.Classes d p k m :=
  hOneRestriction d p k _ _ (S.anti h)

abbrev Chars := Module.DirectLimit (S.F p k) (S.transition p k)
abbrev Cohomology := Module.DirectLimit (S.Classes d p k) (S.res d p k)

def eval : S.Chars p k →ₗ[k] V p.ker k :=
  Module.DirectLimit.lift k _ (S.F p k) (S.transition p k)
    (fun n => restrict (ker_le p (S.U n))) (by intros; rfl)

theorem eval_at (n : ℕ) (x : S.F p k n) :
    S.eval p k (Module.DirectLimit.of k _ (S.F p k) (S.transition p k) n x) =
      restrict (ker_le p (S.U n)) x := Module.DirectLimit.lift_of _ _ x

variable [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E]
    [IsTopologicalGroup K] [CompactSpace K]

theorem bijective (op : IsOpenMap p) : Function.Bijective (S.eval p k) := by
  constructor
  · intro z z' hz
    obtain ⟨i,x,y,rfl,rfl⟩ := Module.DirectLimit.exists_of₂ z z'
    rw [eval_at,eval_at] at hz
    have zero : restrict (ker_le p (S.U i)) (x-y) = 0 :=
      (map_sub (restrict (ker_le p (S.U i))) x y).trans (sub_eq_zero.mpr hz)
    obtain ⟨W,le,van⟩ := (eventually_zero op (x-y)).mp zero
    obtain ⟨n,hn⟩ := S.cofinal W
    let j := max i n
    have ji : i ≤ j := le_max_left _ _
    have jw : S.U j ≤ W := (S.anti (le_max_right i n)).trans hn
    have zero' : S.transition p k i j ji (x-y) = 0 :=
      (congrArg (restrict (show pre p (S.U j) ≤ pre p W from Subgroup.comap_mono jw)) van).trans
        (map_zero _)
    have eq : S.transition p k i j ji x = S.transition p k i j ji y := by
      rwa [map_sub,sub_eq_zero] at zero'
    exact (Module.DirectLimit.of_f (hij := ji)).symm.trans
      ((congrArg (Module.DirectLimit.of k _ (S.F p k) (S.transition p k) j) eq).trans Module.DirectLimit.of_f)
  · intro f
    obtain ⟨W,F,rfl⟩ := extend op f
    obtain ⟨n,hn⟩ := S.cofinal W
    exact ⟨_,S.eval_at p k n (restrict
      (show pre p (S.U n) ≤ pre p W from Subgroup.comap_mono hn) F)⟩

def degree_one [Group.FG Γ] (dense : DenseRange d) (full : Cofinal d) (ct : Continuous p)
    (op : IsOpenMap p) [CharP k 2] :
    S.Cohomology d p k ≃ₗ[k] V p.ker k :=
  let change : S.Chars p k ≃ₗ[k] S.Cohomology d p k :=
    Module.DirectLimit.congr (fun i => compareLevel dense full ct 2 (by decide) (OrderDual.toDual (S.U i)))
      (fun _ _ h => compatible dense full ct 2 (by decide) _ _ (S.anti h))
  change.symm.trans (LinearEquiv.ofBijective _ (S.bijective p k op))

end Chain
end
end ACSP.Levels
