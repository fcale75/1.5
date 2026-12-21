import ACSP.HerbrandIndex
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.FreeModule.Int

/-! # The integral permutation module, one coordinate for each point

For a cyclic action the difference identifies any two basis vectors
in the same orbit. The norm sends a basis vector to the sum over its
orbit multiplied by the order of its stabilizer.
-/
namespace ACSP.Herbrand
noncomputable section
open Finset
open scoped Classical
local notation "Z" => Multiplicative ℤ
variable {X Y : Type} [Fintype X] [Fintype Y]
    (q : X → Y) (s : Equiv.Perm X) (e : Y → ℕ)

/-- The fibers of q are exactly the orbits of s. -/
structure Orbits (q : X → Y) (s : Equiv.Perm X) : Prop where
  onto : Function.Surjective q
  step : ∀ x, q (s x) = q x
  trans : ∀ a b, q a = q b → ∃ n : ℕ, (s^n) a = b

def replicate : (Y → Z) →* (X → Z) where
  toFun u := fun x => u (q x)
  map_one' := rfl
  map_mul' _ _ := rfl

def total : (X → Z) →* (Y → Z) where
  toFun u := fun y => ∏ x with q x = y, u x
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [prod_mul_distrib]

def weight : (Y → Z) →* (Y → Z) where
  toFun u := fun y => u y ^ e y
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_pow]

def permNorm := (replicate q).comp ((weight e).comp (total q))

def permDiff : (X → Z) →* (X → Z) where
  toFun u := fun x => u x / u (s x)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_div_mul_comm]

omit [Fintype X] [Fintype Y] in
theorem along {q : X → Y} {s : Equiv.Perm X} (o : Orbits q s)
    {A : Type*} (u : X → A) (fixed : ∀ a, u (s a) = u a)
    {a b : X} (h : q a = q b) : u b = u a := by
  obtain ⟨n,rfl⟩ := o.trans a b h
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,fixed,ih]

omit [Fintype Y] in
theorem total_onto (onto : Function.Surjective q) : Function.Surjective (total q) := by
  choose r hr using onto
  intro u
  refine ⟨fun x => if x = r (q x) then u (q x) else 1,?_⟩
  funext y
  change (∏ x with q x = y, if x = r (q x) then u (q x) else 1) = u y
  rw [prod_eq_single (r y)]
  · simp [hr]
  · intro x hx ne
    rw [(mem_filter.mp hx).2,ite_eq_right ne]
  · simp [hr]

omit [Fintype X] [Fintype Y] in
theorem fixed_range (o : Orbits q s) : (permDiff s).ker = (replicate q).range := by
  ext u
  have iff : u ∈ (permDiff s).ker ↔ ∀ a, u (s a) = u a := by
    rw [MonoidHom.mem_ker,funext_iff]
    exact forall_congr' fun a => div_eq_one.trans eq_comm
  rw [iff]
  constructor
  · intro h
    choose r hr using o.onto
    exact ⟨fun y => u (r y),funext fun a => along o u h (hr (q a)).symm⟩
  rintro ⟨v,rfl⟩ a
  exact congrArg v (o.step a)

theorem powers_index (m : ℕ) : (powMonoidHom m : Z →* Z).range.index = m := by
  have h : (powMonoidHom m : Z →* Z).range.toAddSubgroup =
      AddSubgroup.zmultiples (m : ℤ) := by
    have test (a : ℤ) : (∃ x : Z, (x^m).toAdd = a) ↔ a ∈ AddSubgroup.zmultiples (m:ℤ) := by
      rw [AddSubgroup.mem_zmultiples_iff]
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x.toAdd,by simp [toAdd_pow,mul_comm]⟩
      rintro ⟨n,rfl⟩
      exact ⟨Multiplicative.ofAdd n,by simp [toAdd_pow,mul_comm]⟩
    exact AddSubgroup.ext test
  rw [← Subgroup.index_toAddSubgroup,h]
  exact (Int.index_zmultiples _).trans (Int.natAbs_natCast _)

theorem weight_index : (weight e).range.index = ∏ y, e y := by
  have h : (weight e).range = Subgroup.pi Set.univ
      (fun y => (powMonoidHom (e y) : Z →* Z).range) := by
    ext u
    constructor
    · rintro ⟨a,rfl⟩ y _
      exact ⟨a y,rfl⟩
    intro hu
    choose a ha using fun y => hu y (Set.mem_univ y)
    exact ⟨a,funext ha⟩
  rw [h,Subgroup.index_pi]
  exact prod_congr rfl fun y _ => powers_index _

theorem perm_zero (o : Orbits q s) :
    order (permNorm q e) (permDiff s) = ∏ y, e y := by
  have inj : Function.Injective (replicate q) := by
    intro a b h
    funext y
    obtain ⟨x,rfl⟩ := o.onto y
    exact congrFun h x
  have h : (permNorm q e).range = (weight e).range.map (replicate q) := by
    rw [permNorm,← MonoidHom.map_range,← MonoidHom.map_range,
      MonoidHom.range_eq_top.mpr (total_onto q o.onto),Subgroup.map_top]
  rw [order,h,fixed_range q s o,← Subgroup.map_top (replicate q),
    Subgroup.relIndex_map_map_of_injective _ _ inj,Subgroup.relIndex_top_right,weight_index]

end
end ACSP.Herbrand
