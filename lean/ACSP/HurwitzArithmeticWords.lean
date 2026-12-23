import ACSP.HurwitzSplitGenerators

/-! # The generators give every integral isometry up to sign

Only generation is needed for this step. The covering hypothesis
is used separately to identify the kernel of the presentation.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
variable {F : Type} [Field F]
local notation "M₂" => Matrix (Fin 2) (Fin 2) F
local notation "I₆" => Fin 3 ⊕ Fin 3
local notation "M₆" => Matrix I₆ I₆ F
local notation "M₀" => Matrix (Fin 3) (Fin 3) order
open FiniteModel Words Sp
open Words.Thirteen

def wordMap : H →* Projective :=
  (generators.realize relations_hold).comp presentation.symm.toMonoidHom

theorem word_surjective : Function.Surjective wordMap :=
  generate_arithmetic.comp presentation.symm.surjective

theorem word_generator (w : Gen) : wordMap (PresentedGroup.of w) = project (generatorLift w) := by
  cases w
  · change generators.realize relations_hold (restore A) = _
    rw [lift_a,restore_a,a,d,map_mul,map_mul,map_mul,map_inv,map_inv,
      show generators.realize relations_hold gens.w = generators.w from
        generators.realize_gen relations_hold 12,
      show generators.realize relations_hold gens.c = generators.c from
        generators.realize_gen relations_hold 3,
      show generators.realize relations_hold gens.u = generators.u from
        generators.realize_gen relations_hold 2,
      show generators.realize relations_hold gens.r = generators.r from
        generators.realize_gen relations_hold 1]
    rfl
  change generators.realize relations_hold (restore B) = _
  rw [lift_b,restore_b,b,map_mul,map_mul,map_pow,
    show generators.realize relations_hold gens.w = generators.w from
      generators.realize_gen relations_hold 12,
    show generators.realize relations_hold gens.t = generators.t from
      generators.realize_gen relations_hold 4,
    show generators.realize relations_hold gens.r = generators.r from
      generators.realize_gen relations_hold 1]
  rfl

theorem word_bijective (h : HoroballCover) : Function.Bijective wordMap :=
  (thirteen_generators h).comp presentation.symm.bijective

theorem linear_generation (U : Subgroup Linear) (sg : signs ≤ U)
    (gen : ∀ w, generatorLift w ∈ U) (g : Linear) : g ∈ U := by
  have all (x : H) : wordMap x ∈ U.map project := by
    obtain ⟨v,rfl⟩ := PresentedGroup.mk_surjective rels x
    induction v using FreeGroup.induction_on with
    | one => rw [map_one,map_one]; exact Subgroup.one_mem _
    | of i => exact ⟨_,gen i,(word_generator i).symm⟩
    | inv_of i ih => rw [map_inv,map_inv]; exact Subgroup.inv_mem _ ih
    | mul u v hu hv => rw [map_mul,map_mul]; exact Subgroup.mul_mem _ hu hv
  obtain ⟨x,eq⟩ := word_surjective (project g)
  obtain ⟨y,hy,ey⟩ := all x
  have h : y⁻¹ * g ∈ signs := (project_eq_one _).mp (by
    rw [map_mul,map_inv,ey,eq,inv_mul_cancel])
  simpa using U.mul_mem hy (sg h)

end
end ACSP.Hurwitz.Arithmetic
