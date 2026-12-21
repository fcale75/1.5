import ACSP.TriangleStabilizer

/-! # Reducing a closed word of transvections by triangles -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

variable [MeasurableSpace (GroupSp I K)] (c : localCocycles (GroupSp I K))
local notation "M" => CircleExtension c

local notation "V" => Vec I K
local notation "E" => axis i K
local notation "F" => dualAxis i K

local notation "L" => liftV i c
local notation "B" => Submodule K (Vec I K)

local notation "N" => mixed i c

variable (tor : ∀ a b, T i c a * T i c b = T i c (a*b))

def edge (v w : V) : M := L (w-v) (form w v)⁻¹

theorem edge_act {v w : V} (nz : form w v ≠ 0) : act (proj (edge i c v w)) v = w := by
  rw [edge,liftV_proj,transv_step _ _ nz]

theorem edge_mem {U : B} {v w : V} (hv : v ∈ U) (hw : w ∈ U) :
    edge i c v w ∈ directions i c U := dir_mem i c (U.sub_mem hw hv) _

include tor
theorem triangle_step {U : B} {v w z : V} (hv : v ∈ U) (hw : w ∈ U) (hz : z ∈ U) (a : K)
    (nz : form w v ≠ 0) (next : form (act (proj (L z a)) w) v ≠ 0) :
    (edge i c v (act (proj (L z a)) w))⁻¹ * L z a * edge i c v w ∈ directions i c (cut U v) := by
  let A := Submodule.span K {z} ⊔ pairSpace v w
  have l : v ∈ A := (le_sup_right : pairSpace v w ≤ A) (pair_left _ _)
  have m : w ∈ A := (le_sup_right : pairSpace v w ≤ A) (pair_right _ _)
  have n : z ∈ A := (le_sup_left : Submodule.span K {z} ≤ A) (Submodule.mem_span_singleton_self _)
  have y := dir_mem i c n a
  apply triangle_stabilizer i c tor nz hv hw hz
  · exact (directions i c A).mul_mem ((directions i c A).mul_mem
      ((directions i c A).inv_mem (edge_mem i c l (dir_preserves i c y m))) y) (edge_mem i c l m)
  rw [map_mul,map_mul,map_inv,act_mul,act_mul,edge_act i c nz]
  have b := act_return (proj (edge i c v (act (proj (L z a)) w))) v
  rwa [edge_act i c next] at b

theorem path {U : B} {v : V} (hv : v ∈ U) {g : M} (hg : g ∈ directions i c U) :
    ∃ s : Finset (M), (∀ h ∈ s, h ∈ directions i c U) ∧ g ∈ s ∧
      ∀ x ∈ U, (∀ h ∈ s, form (act (proj h) x) v ≠ 0) →
        (edge i c v (act (proj g) x))⁻¹ * g * edge i c v x ∈ directions i c (cut U v) := by
  classical
  refine dir_induction i c hg (P := fun y =>
    ∃ s : Finset (M), (∀ h ∈ s, h ∈ directions i c U) ∧ y ∈ s ∧
      ∀ x ∈ U, (∀ h ∈ s, form (act (proj h) x) v ≠ 0) →
        (edge i c v (act (proj y) x))⁻¹ * y * edge i c v x ∈ directions i c (cut U v)) ?_ ?_
  · refine ⟨{1},?_,Finset.mem_singleton_self _,?_⟩
    · intro h hh
      rw [Finset.mem_singleton.mp hh]
      exact (directions i c U).one_mem
    intro x _ _
    rw [map_one,act_one,mul_one,inv_mul_cancel]
    exact (directions i c _).one_mem
  rintro z hz a y hy ⟨s,hs,ys,h⟩
  refine ⟨insert (L z a * y) s,?_,Finset.mem_insert_self _ _,?_⟩
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact (directions i c _).mul_mem (dir_mem i c hz a) hy
    exact hs l hl
  intro x hx avoid
  have old (l) (hl : l ∈ s) := avoid l (Finset.mem_insert_of_mem hl)
  have last := avoid _ (Finset.mem_insert_self _ _)
  rw [map_mul,act_mul] at last ⊢
  have f := triangle_step i c tor hv (dir_preserves i c hy hx) hz a (old y ys) last
  have m := (directions i c _).mul_mem f (h x hx old)
  convert m using 1
  group

end RankOne

end
end ACSP.Sp

