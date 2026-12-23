import ACSP.HurwitzCompactRestriction

/-! # A character of the congruence quotient kills elements approaching one by odd powers -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

open Sp.Parameter LevelSpace
variable {F : Type} [Field F] [Fintype F] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient F G}

open Levels Kernel CentralRestriction
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    {k : Type} [Field k] [CharP k 2]
    {L : LinearLift R C}

namespace CompactLevel
variable (A : CompactLevel L E)

open Topology Filter
variable {B : Type} [Group B] [TopologicalSpace B] [T2Space B]
    (π : E →* B)

omit [IsTopologicalGroup E] [CompactSpace E] in
theorem value_odd (f : Kernel.V A.U k) (x : A.U) {n : ℕ} (hn : Odd n) :
    f.val (x^n) = f.val x := by
  obtain ⟨m,rfl⟩ := hn
  have z : f.val (x^2) = 0 := by
    rw [sq,f.property.1,← two_smul k]
    simp [show (2:k) = 0 by simpa using CharP.cast_eq_zero k 2]
  have h (i : ℕ) : f.val ((x^2)^i) = 0 := by
    induction i with
    | zero => rw [pow_zero,at_one]
    | succ i ih => rw [pow_succ,f.property.1,z,ih,add_zero]
  rw [pow_succ,pow_mul,f.property.1,h,zero_add]

theorem kill_odd_limit (ct : Continuous π) (f : Kernel.V A.U k)
    (van : ∀ y : A.U, π y.val = 1 → f.val y = 0)
    (x : A.U) {p : ℕ} (odd : Odd p)
    (lim : Tendsto (fun n : ℕ => π x.val ^ (p^n)) atTop (𝓝 1)) :
    f.val x = 0 := by
  let P : A.U → B := fun y => π y.val
  have co : Continuous P := ct.comp continuous_subtype_val
  have compact : CompactSpace A.U := isCompact_iff_compactSpace.mp
    (show IsCompact (A.U : Set E) from
      (show OpenSubgroup E from ⟨A.U,A.open_ker⟩).isClosed.isCompact)
  have closed := ((f.property.2.isClosed_fiber (f.val x)).isCompact.image co).isClosed
  have mem := closed.mem_of_tendsto lim (Eventually.of_forall fun n =>
    ⟨x^(p^n),A.value_odd f x odd.pow,show π (x.val^(p^n)) = _ from map_pow π _ _⟩)
  obtain ⟨y,hy,e⟩ := mem
  exact (show f.val y = f.val x from hy).symm.trans (van y e)

end CompactLevel

end
end ACSP.Hurwitz.Arithmetic
