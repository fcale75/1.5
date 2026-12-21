import ACSP.ReflectionRoot
import ACSP.FromInversion

/-!
# The square in the full odd product

In integral symplectic coordinates the reflection is +1 on a
distinguished plane and -1 on every other plane. Only the product
description of the initial level is required to assemble the roots.
-/
namespace ACSP.Arithmetic
open Matrix Sp Sp.ReflectionRoot
noncomputable section
variable {G I J : Type} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
    {P : J → Type} [∀ j, Field (P j)] {U : OpenSubgroup G}

structure OddProduct (U : OpenSubgroup G) (I : Type) [Fintype I] [DecidableEq I]
    (P : J → Type) [∀ j, Field (P j)] where
  axis : I
  O : ∀ j, Subring (P j)
  π : ∀ j, G →* GroupSp I (P j)
  full : ∀ g : ∀ j, GroupSp I (P j), (∀ j a b, (g j).val a b ∈ O j) →
    ∃ s : U.toSubgroup, ∀ j, π j s.val = g j

namespace OddProduct
variable (B : OddProduct U I P)

def two : Subgroup G := U.toSubgroup ⊓ ⨅ j, (B.π j).ker

theorem le : B.two ≤ U.toSubgroup := inf_le_left

theorem ker (j : J) : B.two ≤ (B.π j).ker :=
  inf_le_right.trans (iInf_le _ j)

def reflection (r : G) : Prop :=
  r ∈ U ∧ ∀ j,
    let A : Matrix I I (P j) := first B.axis - (1 - first B.axis)
    (B.π j r).val = fromBlocks A 0 0 A

theorem root {r : G} (h : B.reflection r) :
    ∃ s : U.toSubgroup, (∀ j, B.π j s.val = turn B.axis) ∧
      r * (s.val^2)⁻¹ ∈ B.two := by
  obtain ⟨s,hs⟩ := B.full (fun _ => turn B.axis) (fun j => integral B.axis (B.O j))
  refine ⟨s,hs,U.mul_mem h.1 (U.inv_mem (U.pow_mem s.property 2)),?_⟩
  apply Subgroup.mem_iInf.mpr
  intro j
  have eq : B.π j r = (turn B.axis)^2 := Subtype.ext ((h.2 j).trans (square B.axis).symm)
  rw [MonoidHom.mem_ker,map_mul,map_inv,map_pow,hs,eq,mul_inv_cancel]

end OddProduct
end
end ACSP.Arithmetic
