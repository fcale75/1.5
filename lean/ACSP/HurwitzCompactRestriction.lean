import ACSP.HurwitzCompactReduction

/-! # Restricting completed level characters to a closed normal subgroup

If the kernel of restriction is fixed, the preimage of the fixed
characters is also fixed. This uses only the abelianization of the
presentation, by pulling back the difference homomorphism.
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

variable [N.Normal] {K : Subgroup E} [K.Normal]

def toKernel (le : K ≤ A.U) : LevelSpace.Space k N →ₗ[k] Kernel.V K k :=
  (Levels.restrict le).comp A.extend

theorem restrict_action (le : K ≤ A.U) (a : E) (t : GroupSp (Fin 3) F)
    (h : A.j a = (1,t)) (f : LevelSpace.Space k N) :
    A.toKernel le (onLevel R k (C.π t) f) = onV E K k a (A.toKernel le f) := by
  rw [toKernel,LinearMap.comp_apply,A.extend_symplectic a t h]
  rfl

theorem fixed_of_differences (R : Reduction N G) (f : LevelSpace.Space k N)
    (h : ∀ g b, onLevel R k b (onLevel R k g f - f) = onLevel R k g f - f) :
    ∀ g, onLevel R k g f = f := by
  intro g
  obtain ⟨w,hw⟩ := R.onto (1,g)
  have hp : R.p w = g := congrArg Prod.snd hw
  apply sub_eq_zero.mp
  apply AddMonoidHom.ext
  intro n
  let a : H → LevelSpace.Space k N := fun x => onLevel R k (R.p x) f - f
  have add (x y : H) : a (x*y) = a x + a y := by
    unfold a
    rw [map_mul,map_mul,LinearEquiv.mul_apply]
    have b := h (R.p y) (R.p x)
    rw [map_sub] at b
    rw [← b]
    abel
  rw [← hp]
  exact no_additive_character (fun x => a x n)
    (fun x y => by rw [add]; rfl) w

theorem fixed_of_invariant (le : K ≤ A.U)
    (fixed : ∀ f : LevelSpace.Space k N, A.toKernel le f = 0 → ∀ g, onLevel R k g f = f)
    (f : LevelSpace.Space k N) (h : ∀ a : E, onV E K k a (A.toKernel le f) = A.toKernel le f) :
    ∀ g, onLevel R k g f = f := by
  apply fixed_of_differences
  intro g
  obtain ⟨t,rfl⟩ := C.onto g
  obtain ⟨a,ha⟩ := A.onto (1,t)
  apply fixed
  rw [map_sub,A.restrict_action le a t ha,h,sub_self]

end CompactLevel

end
end ACSP.Hurwitz.Arithmetic
