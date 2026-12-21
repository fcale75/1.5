import ACSP.AdelicCompact

/-! # Changing finitely many factors of a compact open subgroup -/
namespace ACSP.LocalGroups
open Topology Filter RestrictedProduct
noncomputable section
variable {ι : Type} (L : LocalGroups ι)

structure Box (L : LocalGroups ι) where
  U : ∀ v, OpenSubgroup (L.G v)
  compact : ∀ v, IsCompact (U v : Set (L.G v))
  equal : ∀ᶠ v in cofinite, U v = L.K v

namespace Box
variable {L} (S : Box L)

theorem opened : IsOpen {g : L.H | ∀ v, g v ∈ S.U v} := by
  let A := {v | ¬ S.U v = L.K v}
  have fin : A.Finite := eventually_cofinite.mp S.equal
  have a : IsOpen {g : L.H | ∀ v, S.U v = L.K v → g v ∈ L.K v} :=
    isOpen_forall_imp_mem (R := L.G) (A := fun v => (L.K v : Set _))
      (fun v => (L.K v).isOpen) (p := fun v => S.U v = L.K v)
  have b : IsOpen {g : L.H | ∀ v ∈ A, g v ∈ S.U v} :=
    (isOpen_set_pi fin (fun v _ => (S.U v).isOpen)).preimage continuous_coe
  convert a.inter b using 1
  ext g
  constructor
  · exact fun h => ⟨fun v e => e ▸ h v,fun v _ => h v⟩
  intro h v
  by_cases e : S.U v = L.K v
  · rw [e]; exact h.1 v e
  exact h.2 v e

def level : OpenSubgroup L.H where
  carrier := {g | ∀ v, g v ∈ S.U v}
  one_mem' v := (S.U v).one_mem
  mul_mem' a b v := (S.U v).mul_mem (a v) (b v)
  inv_mem' a v := (S.U v).inv_mem (a v)
  isOpen' := S.opened

theorem level_compact : IsCompact (S.level : Set L.H) :=
  L.compact_box _ S.compact (S.equal.mono (fun _ e => by rw [e]))

theorem assemble (g : ∀ v, L.G v) (hg : ∀ v, g v ∈ S.U v) :
    ∃ x : L.H, x ∈ S.level ∧ ∀ v, x v = g v := by
  have int : ∀ᶠ v in cofinite, g v ∈ L.K v :=
    S.equal.mono (fun v e => e ▸ hg v)
  exact ⟨RestrictedProduct.mk g int,hg,fun _ => rfl⟩

end Box
end
end ACSP.LocalGroups
