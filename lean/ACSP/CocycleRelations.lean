import ACSP.CircleExtension
import Mathlib.GroupTheory.FreeGroup.Basic

/-! # Evaluating products of commutators on a central extension -/
namespace ACSP.Kernel
open scoped commutatorElement
noncomputable section
variable {G E : Type} [Group G] [Group E]

namespace Relations
open CircleExtension

def value (G : Type) [Group G] : FreeGroup G →* G := FreeGroup.lift id

abbrev derived (G : Type) := commutator (FreeGroup G)

def projection (G : Type) [Group G] : derived G →* G :=
  (value G).comp (derived G).subtype

abbrev relations (G : Type) [Group G] := (projection G).ker

theorem value_on (g : G) : value G (FreeGroup.of g) = g := FreeGroup.lift_apply_of

theorem full [Group.IsPerfect G] : Function.Surjective (projection G) := by
  have surj : Function.Surjective (value G) := fun g => ⟨_,value_on g⟩
  have e : (derived G).map (value G) = ⊤ := by
    rw [derived,commutator_def,Subgroup.map_commutator,Subgroup.map_top,
      MonoidHom.range_eq_top.mpr surj]
    exact Group.IsPerfect.commutator_eq_top
  intro g
  obtain ⟨w,hw,eq⟩ := Subgroup.mem_map.mp (show g ∈ (derived G).map (value G) by rw [e]; trivial)
  exact ⟨⟨w,hw⟩,eq⟩

variable [MeasurableSpace G] (b c : localCocycles G)
def evaluate (b : localCocycles G) : FreeGroup G →* CircleExtension b :=
  FreeGroup.lift (section₀ b)

theorem base_word (w : FreeGroup G) : (evaluate b w).base = value G w :=
  FreeGroup.lift_unique (proj.comp (evaluate b)) (f := id) (by
    intro g
    rw [MonoidHom.comp_apply,evaluate,FreeGroup.lift_apply_of]
    rfl)

theorem coord_add (w : FreeGroup G) :
    (evaluate (b+c) w).coord = (evaluate b w).coord + (evaluate c w).coord := by
  induction w using FreeGroup.induction_on with
  | one => simp only [map_one]; exact (zero_add _).symm
  | of x =>
    simp only [evaluate,FreeGroup.lift_apply_of]
    exact (zero_add _).symm
  | inv_of x _ =>
    simp only [map_inv,evaluate,FreeGroup.lift_apply_of]
    change (b.val (x⁻¹,x) + c.val (x⁻¹,x)) - 0 = b.val (x⁻¹,x) - 0 + (c.val (x⁻¹,x) - 0)
    simp
  | mul x y hx hy =>
    simp only [map_mul,coord_mul,base_word,hx,hy,AddSubgroup.coe_add,Pi.add_apply]
    abel

/-- For a coboundary the discrepancy between the chosen lift and
a homomorphic section is a character on the free group. -/
theorem boundary_word (h : b ∈ borelBoundaries (1 : Unit →* G)) (w : relations G) :
    (evaluate b w.val.val).coord = 0 := by
  obtain ⟨t,_,ht⟩ := h
  let f := fun a => (evaluate b a).coord - t (value G a)
  have add (x y) : f (x*y) = f x + f y := by
    unfold f
    rw [map_mul,coord_mul,base_word,base_word,ht,map_mul]
    abel
  let χ := MonoidHom.mk' (fun a => Multiplicative.ofAdd (f a))
    (fun x y => congrArg Multiplicative.ofAdd (add x y))
  have zero : χ w.val.val = 1 := Abelianization.commutator_subset_ker χ w.val.property
  have ht1 : t 1 = 0 := by simpa [b.property.2.1] using (ht 1 1).symm
  have base : value G w.val.val = 1 := w.property
  have e : (evaluate b w.val.val).coord - t (value G w.val.val) = 0 :=
    congrArg Multiplicative.toAdd zero
  rwa [base,ht1,sub_zero] at e

end Relations

end
end ACSP.Kernel

