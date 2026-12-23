import ACSP.HurwitzLevelModel
import Mathlib.FieldTheory.Perfect

/-!
# Frobenius on the two cubic characters

The coefficient automorphism acts by postcomposition on additive
characters. Evaluating on a lift of the cubic generator verifies
the change of eigenvalue.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent CentralRestriction FixedLine
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]

namespace Reduction
variable (R : Reduction N G) (t : k)

theorem piece_iff (s : H) (gen : cubic s = unit) (triv : R.p s = 1)
    (f : Space k N) : f ∈ R.piece t ↔
      ∀ n : N, f (.ofMul (conjugate N s n)) = t * f (.ofMul n) := by
  have eq : R.full k (unit⁻¹,1) = action k N s⁻¹ := by
    rw [← R.full_apply,map_inv,map_inv,gen,triv,inv_one]
  change f ∈ eigenspace (operator (R.full k)) t ↔ _
  rw [mem_eigenspace_iff]
  change R.full k (unit⁻¹,1) f = t • f ↔ _
  rw [eq]
  change precompose k N (s⁻¹)⁻¹ f = t • f ↔ _
  rw [inv_inv]
  exact ⟨fun h n => DFunLike.congr_fun h (.ofMul n),fun h => AddMonoidHom.ext fun x => h x.toMul⟩

def changeCoeffs (r : k ≃+* k) : R.piece t →+ R.piece (r t) :=
  AddMonoidHom.mk' (M := ↥(R.piece t)) (G := ↥(R.piece (r t))) (fun f => ⟨r.toAddMonoidHom.comp f.val,by
    obtain ⟨s,gen,triv,_⟩ := R.lift_unit
    rw [R.piece_iff _ s gen triv]
    intro n
    change r (f.val (.ofMul (conjugate N s n))) = r t * r (f.val (.ofMul n))
    rw [(R.piece_iff _ s gen triv _).mp f.property n,map_mul]⟩) (by
      intro f h
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro n
      exact map_add r (f.val n) (h.val n))

theorem change_bijective (r : k ≃+* k) : Function.Bijective (R.changeCoeffs t r) := by
  constructor
  · intro f h e
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro n
    exact r.injective (congrArg (fun v : R.piece (r t) => v.val n) e)
  intro f
  have mem : r.symm.toAddMonoidHom.comp f.val ∈ R.piece t := by
    obtain ⟨s,gen,triv,_⟩ := R.lift_unit
    rw [R.piece_iff _ s gen triv]
    intro n
    change r.symm (f.val (.ofMul (conjugate N s n))) = t * r.symm (f.val (.ofMul n))
    rw [(R.piece_iff _ s gen triv _).mp f.property n,map_mul,RingEquiv.symm_apply_apply]
  exact ⟨⟨_,mem⟩,Subtype.ext (AddMonoidHom.ext fun n => r.apply_symm_apply (f.val n))⟩

theorem same_dimension (r : k ≃+* k) :
    finrank k (R.piece t) = finrank k (R.piece (r t)) := by
  let e := AddEquiv.ofBijective (R.changeCoeffs t r) (R.change_bijective t r)
  have sm (a : k) (m : R.piece t) : e (a • m) = r a • e m :=
    Subtype.ext (AddMonoidHom.ext fun n => map_mul r a (m.val n))
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv r e r.bijective sm)

open groupCohomology

theorem binary_dimension [Finite G] [CharP k 2] [PerfectRing k 2]
    (root : t^2+t+1 = 0) (no : Subsingleton (R.piece (1 : k))) :
    finrank F (H1 (Rep.trivial F N F)) = 2 * finrank k (R.piece t) := by
  have := R.index
  have : FiniteDimensional F (Characters N) := level_finite N
  have : FiniteDimensional k (Space k N) := level_finite N
  let u := LinearEquiv.ofBijective _ (split_bijective _ (operator_cube (R.full k)) t root no)
  have e : finrank k (R.piece t) = finrank k (R.piece (t^2)) :=
    R.same_dimension t (frobeniusEquiv k 2)
  have : Module.Free k (R.piece t) := Module.Free.of_divisionRing k ↥(R.piece t)
  have : Module.Free k (R.piece (t^2)) := Module.Free.of_divisionRing k ↥(R.piece (t^2))
  have d : finrank k (↥(R.piece t) × ↥(R.piece (t^2))) =
      finrank k (R.piece t) + finrank k (R.piece (t^2)) := finrank_prod
  rw [← character_dimension k N,← u.finrank_eq]
  refine d.trans ?_
  rw [← e,two_mul]

end Reduction

end
end ACSP.Hurwitz.LevelSpace
