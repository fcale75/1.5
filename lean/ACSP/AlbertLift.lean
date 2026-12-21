import ACSP.AlbertOrbit

/-!
# Lifting a commutator to the quaternionic subgroup

For p = gx in the subalgebra the lift is (2p - 1)(2x - 1).
Multiplication by the second factor recovers the first matrix.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian
open scoped Matrix commutatorElement
noncomputable section

variable {F D O : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    [NonAssocRing O] [Module F O] [StarRing O]
    (B : QuaternionModel F D) (C : Coordinates F D O) {d : Fˣ}
    {S : ScalarStar F O}
local notation "H" => gram (D := D) (d : F)
local notation "G" => automorphisms (weights d) S

theorem axis_inverse : (axis (D := D) d)⁻¹ = axis d := rfl

namespace Coordinates

theorem in_plane {p : Mat O} (mem : ∀ i j, p i j ∈ LinearMap.range C.incl) :
    C.join (C.first p) 0 = p := by
  have e : C.last p = 0 := by
    ext i j
    obtain ⟨z,hz⟩ := mem i j
    change (C.pair (p i j)).2 = 0
    rw [← hz,C.pair_incl]
  rw [← e,C.join_parts]

theorem first_idempotent {p : Mat O} (hp : C.join (C.first p) 0 = p) (e : p * p = p) :
    C.first p * C.first p = C.first p := by
  have a : correction (0 : Mat D) = 0 := by ext; simp [correction]
  have b := congrArg C.first (show C.join (C.first p) 0 * C.join (C.first p) 0 = p by rw [hp,e])
  rw [C.join_square,C.first_join,a,smul_zero,add_zero] at b
  exact b

theorem first_trace_eq {p : Mat O} {a : Fin 3 → F} (diag : ∀ i, p i i = a i • (1 : O)) :
    tr B (C.first p) = a 0 + a 1 + a 2 := by
  have c (i : Fin 3) : C.first p i i = a i • (1 : D) := by
    change (C.pair (p i i)).1 = _
    rw [diag,map_smul,C.unit]
    rfl
  simp [tr,Fin.sum_univ_three,c,real]

theorem join_symm (Q : Mat D) :
    C.join (symm Q) 0 = C.join Q 0 + C.join Q 0 - 1 := by
  ext i j
  apply C.pair.injective
  rw [C.join_pair,Matrix.sub_apply,Matrix.add_apply,map_sub,map_add,C.join_pair]
  by_cases e : i = j <;> simp [symm,Matrix.one_apply,e,C.unit]

variable [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F]

theorem unique_axis {s : G} (hs : IsAxis s) : C.subgroup B d S (axis d) = s := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  exact Subtype.ext ((axis_formula B C S d x).trans (hs x).symm)

theorem lift_reflection (g : G) {s : G} (hs : IsAxis s)
    {Q : Mat D} (form : Qᴴ * H = H * Q) (e : Q * Q = Q)
    (traceQ : tr B Q = 1) (eq : C.join Q 0 = (moved g).val) :
    C.subgroup B d S (reflect form e) = g * s * g⁻¹ := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  rw [C.subgroup_reflection B form traceQ e,eq,conjugate_axis hs]

variable [Nontrivial O] [FiniteDimensional F O] (M : Composition F O)

include M in
theorem lift_commutator (g : G) {s : G} (hs : IsAxis s)
    (mem : ∀ i j, (moved g).val i j ∈ LinearMap.range C.incl) :
    ∃ a : isometries H, C.subgroup B d S a = ⁅g,s⁆ ∧
      C.join (a * axis d).val.val 0 = (moved g).val + (moved g).val - 1 := by
  let p := moved g
  have eq := C.in_plane mem
  have form := hermitian_iff.mp ((C.split_iff).mp p.property).1
  have e := C.first_idempotent eq (moved_sq g)
  have t : tr B (C.first p.val) = 1 := by
    rw [C.first_trace_eq B (Entries.scalar_entry M p)]
    exact moved_trace M g
  refine ⟨reflect form e * (axis d)⁻¹,?_,?_⟩
  · rw [map_mul,map_inv,C.unique_axis B hs,C.lift_reflection B g hs form e t eq,
      commutatorElement_def]
  rw [inv_mul_cancel_right]
  change C.join (symm (C.first (moved g).val)) 0 = _
  rw [C.join_symm,eq]

end Coordinates
end
end ACSP.Cayley.Double
