import ACSP.HurwitzLinearPairs

/-! # The lift for the two specified finite reductions -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

open Sp.Parameter LevelSpace
variable {F : Type} [Field F] [Fintype F] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient F G}

def integralLift (cover : HoroballCover) (S : Splitting F)
    (images : Gen → GroupSp (Fin 3) F) (red : ∀ w, S.six (generatorLift w) = (images w).val)
    (eq : R.p = S.onWords images red C) : LinearLift R C := by
  let r := S.onLinear images red
  have comm : ∀ x, R.p (liftWords cover x) = C.π (r x) := by
    intro x
    rw [eq,Splitting.onWords,MonoidHom.comp_apply,recover_linear]
    rfl
  have neg : ∀ x, mat x = -1 → r x = negation :=
    fun _ h => Subtype.ext ((opposite_residue S h).trans negation_val.symm)
  refine ⟨liftWords cover,r,comm,?_,?_⟩
  · intro w t ht
    obtain ⟨x,hx⟩ := lift_words_onto cover w
    have e : C.π (t * (r x)⁻¹) = 1 := by
      rw [map_mul,map_inv,← comm,hx,ht,mul_inv_cancel]
    rcases (C.ker _).mp e with a|a
    · exact ⟨x,hx,(mul_inv_eq_one.mp a).symm⟩
    let z := lifts.b ^ 3 * lifts.c
    have hz : liftWords cover z = 1 := (lift_words_one cover z).mpr (.inr triangle_sign)
    refine ⟨z*x,by rw [map_mul,hz,one_mul,hx],?_⟩
    rw [map_mul,neg z triangle_sign,← a,inv_mul_cancel_right]
  intro x hx h
  rcases (lift_words_one cover x).mp hx with m|m
  · exact mat_inj m
  exact (minus_distinct C.two ((neg x m).symm.trans h)).elim

def integralThree (cover : HoroballCover) : LinearLift canonicalThree quotientThree :=
  integralLift cover residue3 split3 reduce_three rfl

def integralFive (cover : HoroballCover) : LinearLift canonicalFive quotientFive :=
  integralLift cover residue5 split5 reduce_five rfl


end
end ACSP.Hurwitz.Arithmetic
