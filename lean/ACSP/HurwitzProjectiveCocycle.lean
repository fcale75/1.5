import ACSP.HurwitzDualEmbedding

/-!
# The cocycle of the mass at zero

The class on the projective group is defined by subtraction
inside the even model. Its pullback gives exactly the cocycle
in the plane calculation.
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

variable (C : CentralQuotient F G) (D : Formulas F k)

open Inflation ProductCohomology

def originClass (g : G) : S F k :=
  ⟨(evenAction C D g (point F k)).val - delta F k,by
    obtain ⟨h,rfl⟩ := C.onto g
    rw [even_apply]
    exact D.mass_difference C.odd C.two h⟩

theorem origin_apply (g : J₃) :
    (originClass C D (C.π g)).val = diff D.Ω g (delta F k) := by
  change (evenAction C D (C.π g) (point F k)).val - delta F k = _
  rw [even_apply]
  rfl

def evenData (gen : Generates (simpleAction C D) (originClass C D)) :
    EvenData (simpleAction C D) (evenAction C D) where
  j := includeS F k
  embed := fun _ _ eq => Subtype.ext (congrArg (fun y : Y F k => y.val) eq)
  equiv := equiv C D
  e := originClass C D
  gen := gen
  y := point F k
  delta _ := rfl

theorem generates {A B L P T X : Type} [Group A] [Group B] [Group L]
    [Group P] [Group T] [Group X] [Finite J₃] (planes : Planes D.Ω A B L P T X) :
    Generates (simpleAction C D) (originClass C D) :=
  inflation_one planes (simpleAction C D) C.π C.onto (simple_apply C D)
    (originClass C D) (origin_apply C D)

include C in
theorem size [DecidableEq F] :
    2 * finrank k (Y F k) = Fintype.card F ^ 3 + 1 := by
  have h := (symmetrize F k).finrank_range_add_finrank_ker
  have n := (dimensions F k C.two).1
  rw [range_S C.two,show finrank k (Functions F k) = Fintype.card F ^ 3 by
    rw [finrank_pi,Fintype.card_fun,Fintype.card_fin]] at h
  unfold Y
  omega

include C in
theorem simple_nontrivial [DecidableEq F] : Nontrivial (S F k) := by
  have n := (dimensions F k C.two).1
  have pos : 1 < Fintype.card F := Fintype.one_lt_card
  have m : 1 < Fintype.card F ^ 3 := one_lt_pow₀ pos (by decide)
  have posS : 0 < finrank k (S F k) := by omega
  exact finrank_pos_iff.mp posS

end
end ACSP.Hurwitz.FiniteModel
