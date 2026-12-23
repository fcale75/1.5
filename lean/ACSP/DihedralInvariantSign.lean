import ACSP.InvariantLocalOrder

/-! # The invariant character with values in the units of the integers -/
namespace ACSP.Arithmetic.Dihedral
open Kernel Topology
noncomputable section

structure CircleGenerator (E C : Type) [Group E] [Group C] [TopologicalSpace C]
    [MulDistribMulAction E C] where
  f : circleCharacters E C
  ne : f.val ≠ 0
  unique : ∀ h : circleCharacters E C, h.val ≠ 0 → h.val = f.val

namespace CircleGenerator
variable {C E : Type} [Group C] [Group E] [TopologicalSpace C] [MulDistribMulAction E C]

def of_two (size : (circleCharacters E C).ncard = 2) : CircleGenerator E C := by
  let f := (other_character size).choose
  have h := (other_character size).choose_spec
  exact ⟨⟨f,h.1⟩,h.2.1,fun g ne => (h.2.2 _ g.property).resolve_left ne⟩

variable (d : CircleGenerator E C)

theorem twice (x : C) : d.f.val x + d.f.val x = 0 := by
  have mem : d.f.val + d.f.val ∈ circleCharacters E C :=
    (circleGroup E C).add_mem d.f.property d.f.property
  have z : d.f.val + d.f.val = 0 := by
    by_contra ne
    have e : d.f.val + d.f.val = d.f.val := d.unique ⟨_,mem⟩ ne
    exact d.ne (add_left_cancel (e.trans (add_zero _).symm))
  exact congrFun z x

open Classical in
def unitOf (z : Kernel.Circle) : ℤˣ := if z = 0 then 1 else -1

theorem unitOf_add {x y : Kernel.Circle} (hx : x+x = 0) (hy : y+y = 0) :
    unitOf (x+y) = unitOf x * unitOf y := by
  by_cases h : x = 0
  · simp [unitOf,h]
  by_cases k : y = 0
  · simp [unitOf,k]
  have e := ((zero_or_half hx).resolve_left h).trans ((zero_or_half hy).resolve_left k).symm
  rw [e,hy]
  simp [unitOf,k]

def sign : C →* ℤˣ :=
  MonoidHom.mk' (fun x => unitOf (d.f.val x)) (fun x y =>
    (congrArg unitOf (d.f.property.1 x y)).trans (unitOf_add (d.twice x) (d.twice y)))

theorem lc : IsLocallyConstant d.sign :=
  (locally_constant_sign d.f.property.2.1 d.twice).comp unitOf

theorem invariant (g : E) (x : C) : d.sign (g • x) = d.sign x :=
  congrArg unitOf (d.f.property.2.2 g x)

theorem minus {x : C} (hx : d.f.val x ≠ 0) : d.sign x = -1 := by
  change unitOf _ = _
  simp [unitOf,hx]

theorem nontrivial : ∃ x, d.sign x = -1 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp d.ne
  exact ⟨x,d.minus hx⟩

end CircleGenerator
end
end ACSP.Arithmetic.Dihedral
