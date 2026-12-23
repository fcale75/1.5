import ACSP.HurwitzDetectedSimple

/-!
# The first cohomology of the simple module from the untwisted rank

Inflate a cocycle to the presentation, then include it in the even
functions. Subtracting its primitive's value at zero times the
point mass leaves a primitive in the simple module. This argument
requires no calculation on the plane subgroups.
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

open Inflation ProductCohomology

omit [N.Normal] in
theorem plain_primitive (all : AllPrincipal (R.coefficients (evenAction C D) 1))
    (c : G → S F k) (hc : One (simpleAction C D) c) :
    ∃ v : Y F k, ∀ g, includeS F k (c g) = evenAction C D g v - v := by
  have h (g l : H) : includeS F k (c (R.p (g*l))) =
      (1 : k) • evenAction C D (R.p g) (includeS F k (c (R.p l))) +
        includeS F k (c (R.p g)) := by
    rw [map_mul,hc _ _,map_add,one_smul,equiv,add_comm]
  obtain ⟨v,hv⟩ := all (fun g => includeS F k (c (R.p g))) h
  change Y F k at v
  refine ⟨v,fun g => ?_⟩
  obtain ⟨a,rfl⟩ := R.onto_projective g
  have e := hv a
  change includeS F k (c (R.p a)) = (1 : k) • evenAction C D (R.p a) v - v at e
  rwa [one_smul] at e

omit [N.Normal] in
theorem generated_of_plain (all : AllPrincipal (R.coefficients (evenAction C D) 1)) :
    Generated C D := by
  let j := includeS F k
  let z := point F k
  have mass (g : G) : j (originClass C D g) = evenAction C D g z - z := rfl
  have act (g : G) (v : S F k) : j (simpleAction C D g v) = evenAction C D g (j v) :=
    (equiv C D g v).symm
  have inj : Function.Injective j := inclusion_injective
  have one : evaluation F k z = 1 := delta_zero
  refine ⟨?_,?_,?_⟩
  · intro g h
    apply inj
    rw [map_add,act,mass,mass,mass,map_mul,LinearEquiv.mul_apply,map_sub]
    abel
  · intro c hc
    obtain ⟨v,h⟩ := plain_primitive R C D all c hc
    let a := evaluation F k v
    have mem : v - a • z ∈ j.range := by
      rw [in_simple]
      change evaluation F k (v - a • z) = 0
      rw [map_sub,map_smul,one,smul_eq_mul,mul_one]
      exact sub_self _
    obtain ⟨w,e⟩ := mem
    refine ⟨a,w,fun g => inj ?_⟩
    rw [map_add,map_smul,diff,map_sub,act,e,mass,map_sub,map_smul,smul_sub]
    change includeS F k (c g) = _
    rw [h]
    abel
  intro a w h
  have fix : a • z - j w = 0 := by
    apply no_fixed C D
    intro g
    have e := congrArg j (h g)
    rw [map_smul,mass,diff,map_sub,act,smul_sub] at e
    rw [map_sub,map_smul]
    exact sub_eq_sub_iff_sub_eq_sub.mpr e
  have u := congrArg (evaluation F k) fix
  rw [map_sub,map_smul,one,smul_eq_mul,mul_one,map_zero] at u
  exact (sub_eq_zero.mp u).trans (evaluation_simple _)


end
end ACSP.Hurwitz.FiniteModel
