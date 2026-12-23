import Mathlib.RingTheory.FiniteType
import Mathlib.LinearAlgebra.Dimension.LinearMap

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type}
namespace Operators
variable (t : ι → Module.End k V)

def invariantSpace (M : Submodule k V) : Prop :=
  ∀ i, ∀ x ∈ M, t i x ∈ M

def generated (M : Submodule k V) : Prop :=
  ∃ s : Finset V, (∀ x ∈ s, x ∈ M) ∧
    ∀ N : Submodule k V, invariantSpace t N → (∀ x ∈ s, x ∈ N) → M ≤ N

abbrev ring := Algebra.adjoin k (Set.range t)

theorem apply_mem {M : Submodule k V} (h : invariantSpace t M) (b : Module.End k V)
    (hb : b ∈ ring t) : ∀ x ∈ M, b x ∈ M := by
  induction hb using Algebra.adjoin_induction with
  | mem b m =>
    obtain ⟨i,rfl⟩ := m
    exact h i
  | algebraMap c => exact fun x hx => M.smul_mem c hx
  | add b c _ _ ib ic => exact fun x hx => M.add_mem (ib x hx) (ic x hx)
  | mul b c _ _ ib ic => exact fun x hx => ib _ (ic x hx)

def over {M : Submodule k V} (h : invariantSpace t M) : Submodule (ring t) V where
  carrier := M
  add_mem' := M.add_mem
  zero_mem' := M.zero_mem
  smul_mem' b _ hx := apply_mem t h _ b.property _ hx

theorem restrict (N : Submodule (ring t) V) :
    invariantSpace t (N.restrictScalars k) :=
  fun i _ hx => N.smul_mem (⟨t i,Algebra.subset_adjoin (Set.mem_range_self i)⟩ : ring t) hx

end Operators
end
end ACSP.Polarization.Finiteness
