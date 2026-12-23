import ACSP.HurwitzLinearCover

/-!
# The sign is a square of a commutator

The cusp generator Cᵢ is a commutator in A and B and its
square is the seventh relation. If one lift of its reduction
squares to the central sign then all do, in particular the
commutator of the lifted words.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


open LevelSpace Words CentralRestriction groupCohomology
variable {N : Subgroup H} [N.Normal] (R : Reduction N G) (C : CentralQuotient F G)

open scoped commutatorElement

def rotation : H := ⁅A^4,(B⁻¹ ^ 3)⁻¹⁆

theorem rotation_square : rotation ^ 2 = 1 := by
  have h := holds _ (List.getElem_mem (l := relations A B) (n := 6)
    (by rw [Words.length]; decide))
  rw [rotation,commutatorElement_def,inv_inv]
  exact h

def SignSquare : Prop := ∃ a : J₃, C.π a = R.p rotation ∧ a^2 = negation

variable {C}

omit [N.Normal] in
theorem same_square {a b : J₃} (h : C.π a = C.π b) : a^2 = b^2 := by
  have z := (C.ker (a*b⁻¹)).mp (by rw [map_mul,map_inv,h,mul_inv_cancel])
  rcases z with e|e
  · rw [mul_inv_eq_one.mp e]
  have eq : a = negation * b := by rw [← e,mul_assoc,inv_mul_cancel,mul_one]
  rw [eq,sq,sq,mul_assoc,← mul_assoc b,negation_central b,← mul_assoc,← mul_assoc,
    negation_sq,one_mul]

variable (C)

omit [N.Normal] in
theorem sign_commutator (sign : SignSquare R C) :
    (forget R C).ker ≤ commutator (linearCover R C) := by
  obtain ⟨a,ha,sq⟩ := sign
  obtain ⟨x,hx⟩ := forget_onto R C (A^4)
  obtain ⟨y,hy⟩ := forget_onto R C ((B⁻¹ ^ 3)⁻¹)
  have h : forget R C ⁅x,y⁆ = rotation := by
    rw [map_commutatorElement,hx,hy,rotation]
  have z : linearPart R C ⁅x,y⁆ ^ 2 = negation :=
    (same_square (C := C) (show C.π (linearPart R C ⁅x,y⁆) = C.π a from
      (show R.p (forget R C ⁅x,y⁆) = _ from (⁅x,y⁆ : linearCover R C).property).symm.trans
        (by rw [h,ha]))).trans sq
  intro v hv
  have q := MonoidHom.mem_ker.mp hv
  have p : R.p (forget R C v) = C.π (linearPart R C v) := v.property
  rw [q,map_one] at p
  rcases (C.ker _).mp p.symm with e|e
  · have u : v = 1 := Subtype.ext (Prod.ext q e)
    rw [u]
    exact Subgroup.one_mem _
  have u : v = ⁅x,y⁆^2 := by
    apply Subtype.ext
    apply Prod.ext
    · change forget R C v = forget R C (⁅x,y⁆^2)
      rw [map_pow,h,rotation_square,q]
    change linearPart R C v = linearPart R C (⁅x,y⁆^2)
    rw [map_pow,z,e]
  rw [u]
  exact Subgroup.pow_mem _ (Subgroup.commutator_mem_commutator
    (Subgroup.mem_top x) (Subgroup.mem_top y)) _

theorem no_characters (sign : SignSquare R C)
    (multiplier : Subsingleton (H2 (Rep.trivial k J₃ k))) :
    Subsingleton (equivariant (Rep.trivial k H k) N) :=
  (invariant_dimensions (forget R C) (forget_onto R C) (sign_commutator R C sign)
    (linearPart R C) (cover_onto R C) N (cover_level R C) multiplier).1


end
end ACSP.Hurwitz.FiniteModel
