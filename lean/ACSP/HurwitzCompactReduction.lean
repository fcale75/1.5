import ACSP.HurwitzCompactAction

/-! # The compact character action depends only on the two finite residues -/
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

omit [CompactSpace E] [CharP k 2] in
theorem inner_trivial (a : E) (ha : A.j a = 1) (u : Kernel.V A.U k) :
    onV E A.U k a u = u := by
  apply Subtype.ext
  funext x
  let b : A.U := ⟨a⁻¹,A.U.inv_mem (MonoidHom.mem_ker.mpr ha)⟩
  exact at_conj u b x

omit [CompactSpace E] [CharP k 2] in
theorem same_action (a b : E) (h : A.j a = A.j b) (u : Kernel.V A.U k) :
    onV E A.U k a u = onV E A.U k b u := by
  have eq := A.inner_trivial (a*b⁻¹) (by rw [map_mul,map_inv,h,mul_inv_cancel])
    (onV E A.U k b u)
  rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel_right] at eq
  exact eq

omit [IsTopologicalGroup E] [CompactSpace E] in
theorem onto : Function.Surjective A.j := by
  intro y
  obtain ⟨x,hx⟩ := L.joint_onto y
  exact ⟨A.d x,(A.extends_joint x).trans hx⟩

variable [N.Normal]

theorem extend_symplectic (a : E) (t : GroupSp (Fin 3) F) (h : A.j a = (1,t))
    (f : LevelSpace.Space k N) :
    A.extend (onLevel R k (C.π t) f) = onV E A.U k a (A.extend f) := by
  obtain ⟨x,hx⟩ := L.joint_onto (1,t)
  have hc : cubic (L.q x) = 1 := congrArg Prod.fst hx
  have hr : L.r x = t := congrArg Prod.snd hx
  rw [A.same_action a (A.d x) (h.trans (hx.symm.trans (A.extends_joint _).symm)),
    ← A.extend_full,hc,hr]
  rfl

end CompactLevel

end
end ACSP.Hurwitz.Arithmetic
