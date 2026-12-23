import ACSP.HurwitzOddPowers

/-! # The kernel of restriction is fixed under the symplectic factor

For each finite symplectic element choose a lift trivial away from p.
Its commutator with a level element has trivial away component and
lies in the first principal subgroup at p. Thus successive p-powers
approach one after projection to the congruence quotient.
-/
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

def CommutatorLimit (p : ℕ) : Prop :=
  ∀ t : GroupSp (Fin 3) F, ∃ a : E, A.j a = (1,t) ∧ ∀ x : A.U,
    Tendsto (fun n : ℕ => π (a⁻¹*x.val*a*x.val⁻¹) ^ (p^n)) atTop (𝓝 1)

variable [N.Normal] {p : ℕ}

theorem kernel_fixed (le : π.ker ≤ A.U) (ct : Continuous π)
    (odd : Odd p) (limit : A.CommutatorLimit π p) (f : LevelSpace.Space k N)
    (zero : A.toKernel le f = 0) : ∀ g, onLevel R k g f = f := by
  have van (x : A.U) (hx : π x.val = 1) : (A.extend f).val x = 0 :=
    congrFun (congrArg Subtype.val zero) (⟨x.val,MonoidHom.mem_ker.mpr hx⟩ : π.ker)
  intro g
  obtain ⟨t,rfl⟩ := C.onto g
  obtain ⟨a,ha,lim⟩ := limit t
  apply A.extend_injective
  rw [A.extend_symplectic a t ha]
  apply Subtype.ext
  funext x
  let y : A.U := a⁻¹ • x
  have eq : (y*x⁻¹).val = a⁻¹*x.val*a*x.val⁻¹ := by
    change a⁻¹*x.val*a⁻¹⁻¹*x.val⁻¹ = _
    rw [inv_inv]
  have h := A.kill_odd_limit π ct (A.extend f) van (y*x⁻¹) odd (by rw [eq]; exact lim x)
  rw [(A.extend f).property.1,at_inv,← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

theorem fixed_mod_invariants (le : π.ker ≤ A.U) (ct : Continuous π)
    (odd : Odd p) (limit : A.CommutatorLimit π p) (f : LevelSpace.Space k N)
    (inv : ∀ a : E, onV E π.ker k a (A.toKernel le f) = A.toKernel le f) :
    ∀ g, onLevel R k g f = f :=
  A.fixed_of_invariant le (A.kernel_fixed π le ct odd limit) f inv

end CompactLevel

end
end ACSP.Hurwitz.Arithmetic
