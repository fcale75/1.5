import ACSP.HurwitzConjugateTwists

/-!
# The twisted simple module from evaluation at the origin

A simple-valued cocycle has both origin values zero, so it
is principal among the even functions by the rank test. The
primitive has zero image in the nontrivial cubic quotient.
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


open LevelSpace Words CentralRestriction LevelCharacters groupCohomology Presentation
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient F G) (D E : Formulas F k)

def evaluation (F k : Type) [Field F] [Field k] : Y F k →ₗ[k] k :=
  (LinearMap.proj (0 : Space F)).comp (Y F k).subtype

theorem evaluation_invariant (g : G) (v : Y F k) :
    evaluation F k (evenAction C D g v) = evaluation F k v := by
  obtain ⟨a,rfl⟩ := C.onto g
  change (evenAction C D (C.π a) v).val 0 = _
  rw [even_apply,D.origin C.odd C.two _ _ v.property]
  rfl

omit [Fintype F] in
theorem inclusion_injective : Function.Injective (includeS F k) :=
  fun _ _ e => Subtype.ext (congrArg (fun y : Y F k => y.val) e)

omit [Fintype F] in
theorem evaluation_simple (v : S F k) : evaluation F k (includeS F k v) = 0 :=
  v.property.1

omit [N.Normal] in
theorem twisted_simple (t : k) (root : t^2+t+1 = 0)
    (test : Detected (R.coefficients (evenAction C D) (character t root)) (evaluation F k)) :
    finrank k (H1 (R.coefficients (simpleAction C D) (character t root))) = 0 := by
  apply vanishes
  intro c hc
  change H → S F k at c
  have act (g h : H) : includeS F k (c (g*h)) =
      character t root g • evenAction C D (R.p g) (includeS F k (c h)) +
        includeS F k (c g) := by
    have a := hc g h
    change c (g*h) = character t root g • simpleAction C D (R.p g) (c h) + c g at a
    rw [a,map_add,map_smul,← equiv]
  obtain ⟨v,pr⟩ := test (fun g => includeS F k (c g)) act
    ((evaluation_simple _).trans (evaluation_simple _).symm)
  change Y F k at v
  have eq (g : H) : includeS F k (c g) =
      character t root g • evenAction C D (R.p g) v - v := pr g
  have hv : evaluation F k v = 0 := by
    have e := congrArg (evaluation F k) (eq A)
    rw [evaluation_simple,map_sub,map_smul,evaluation_invariant,smul_eq_mul,
      show character t root A = t by
        change t ^ (cubic (PresentedGroup.of false)).toAdd.val = _
        rw [cubic_generator,show unit.toAdd.val = 1 from rfl,pow_one]] at e
    exact (mul_eq_zero.mp (show (t-1) * evaluation F k v = 0 by
      rw [sub_mul,one_mul,← e])).resolve_left (sub_ne_zero.mpr (LevelData.nontrivial root))
  obtain ⟨w,rfl⟩ := (in_simple v).mpr hv
  refine ⟨w,fun g => ?_⟩
  change c g = character t root g • simpleAction C D (R.p g) w - w
  apply inclusion_injective
  rw [eq,map_sub,map_smul,equiv]


end
end ACSP.Hurwitz.FiniteModel
