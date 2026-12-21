import ACSP.AlbertCornerLift
import ACSP.AlbertTwoEntries
import ACSP.PerfectByReversal
import ACSP.PlaneRows

/-! # Every character of the Albert group has eighth power one on the third-axis stabilizer -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
noncomputable section
variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    {d : Fˣ} {S : ScalarStar F O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))

open Hermitian Hermitian.QuaternionModel Arithmetic
open scoped Quaternion

variable {A : Type} [CommGroup A] {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]

omit [IsScalarTower F O O] [SMulCommClass F O O] in
theorem plane_fourth (B : QuaternionModel F D) (hd : B.definite)
    (norms : PositiveNorms F) (f : isometries (gram (D := D) (d:F)) →* A)
    (a : isometries (gram (D := D) (d:F))) : f a ^ 4 = 1 := by
  have : CharZero D := (RingHom.charZero_iff (algebraMap F D).injective).mp inferInstance
  obtain ⟨g,rfl⟩ := (columnEquiv B d).surjective a
  let χ := f.comp (columnEquiv B d).toMonoidHom
  change χ g ^ 4 = 1
  by_cases iso : ∃ z, (B.hermitian (rowWeights d)).h z z = 0 ∧ z ≠ 0
  · have := (B.isometry_normal (rowWeights d) (Isotropic.normal B (rowWeights d) iso)).1
    have ee : χ g = 1 := Abelianization.commutator_subset_ker χ Group.IsPerfect.mem_commutator
    rw [ee,one_pow]
  exact Reversal.exponent_four norms hd (d := rowWeights d)
    (fun x nx eq => iso ⟨x,eq,nx⟩) (by decide) χ g

variable [Nontrivial O] (M : Composition F O)
    (ξ : F →+* ℝ) (pos : ∀ ν : F →+* ℝ, ∀ x : O, x ≠ 0 → 0 < ν (M.norm x))

omit [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
include ξ pos in
theorem division {L : Type} [Ring L] [StarRing L] [Algebra F L]
    (C : Coordinates F L O) : NoZeroDivisors L := by
  have nz (x : L) (ne : x ≠ 0) : M.norm (C.incl x) ≠ 0 := by
    apply (map_ne_zero ξ).mp
    apply (pos ξ _ _).ne'
    intro ee
    have h := C.pair_incl x
    rw [ee,map_zero] at h
    exact ne (congrArg Prod.fst h.symm)
  constructor
  intro x y xy
  by_contra! h
  have w := mul_ne_zero (nz x h.1) (nz y h.2)
  rw [← M.norm_mul,C.incl_mul,xy,map_zero] at w
  apply w
  apply smul_left_injective F (one_ne_zero : (1:O) ≠ 0)
  dsimp only
  rw [← M.norm_eq,zero_mul,zero_smul]

variable [FiniteDimensional F O] (dim : finrank F O = 8) (norms : PositiveNorms F)

set_option maxHeartbeats 950000 in
include ξ pos dim norms in
theorem exponent_eight (χ : G →* A) (g : G) (fix : g.val (e 2) = e 2) : χ g ^ 8 = 1 := by
  refine stabilizer_eighth M dim ξ (pos ξ) χ ?_ g fix
  intro v w nv eq
  have ani (x) (n : x ≠ 0) : M.norm x ≠ 0 := (map_ne_zero ξ).mp (pos ξ x n).ne'
  obtain ⟨P,a,b,mv,mw⟩ := Composition.containing_pair dim ani v.2 w.2
  obtain ⟨C,inc,_⟩ := P.doubling dim (Composition.trace_regular ani) a b
  have := division M ξ pos C
  let _ := P.divisionRing
  have hd : P.model.definite := by
    intro ν
    have p (y : O) (n : -M.norm y ≠ 0) : ν (-M.norm y) < 0 := by
      rw [map_neg]
      apply neg_neg_of_pos
      apply pos ν y
      intro hy
      apply n
      rw [hy,show M.norm 0 = 0 by simpa using M.norm_smul 0 0,neg_zero]
    exact ⟨p P.i a,p P.j b⟩
  obtain ⟨u,act⟩ := rotate_block (d := d) (S := S) C M P.model v w
    (by rw [inc]; exact mv) (by rw [inc]; exact mw) nv eq
  refine ⟨C.subgroup P.model d S u,?_,act⟩
  exact plane_fourth P.model hd norms (χ.comp (C.subgroup P.model d S)) u

end
end ACSP.Cayley.Double.Corner
