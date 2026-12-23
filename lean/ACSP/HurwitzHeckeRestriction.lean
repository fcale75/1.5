import ACSP.HurwitzHeckePrimes
import ACSP.HurwitzAdelicQuotient

/-! # Degree eigencharacters surviving on the congruence kernel modulo invariants -/
namespace ACSP.Hurwitz.Hecke
open Words FiniteModel ACSP.Hurwitz.Arithmetic.ResiduePencil groupCohomology
open LevelSpace CentralRestriction
noncomputable section
variable {k G : Type} [Field k] [CharP k 2] [Group G] {N : Subgroup H} [N.Normal]
    (R : Reduction N G) (t : k) (root : t^2+t+1 = 0)
set_option maxHeartbeats 2800000

open CubicDescent Module
theorem compare {K X W W' : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
    [FiniteDimensional K X] (E : Submodule K X) (q : X →ₗ[K] W) (r : X →ₗ[K] W')
    (ker : q.ker ≤ r.ker) : finrank K (E.map r) ≤ finrank K (E.map q) := by
  have le : (q.comp E.subtype).ker ≤ (r.comp E.subtype).ker := fun _ h => ker h
  have d := Submodule.finrank_mono le
  have a := (q.comp E.subtype).finrank_range_add_finrank_ker
  have b := (r.comp E.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype] at a b
  omega

theorem image_bound [Finite G] (m : ℕ) (h : bounds R t root m)
    {W : Type} [AddCommGroup W] [Module F W] (q : Characters N →ₗ[F] W)
    (fix : ∀ f, q f = 0 → ∀ g, onLevel R F g f = f) :
    m^3 - 1 ≤ finrank F ((binary R t root).map q) := by
  have := R.index
  have : FiniteDimensional F (Characters N) := level_finite N
  have ker : q.ker ≤ fixedBinary N := by
    intro f hf g hg n
    have eq := fix f (LinearMap.mem_ker.mp hf) (R.p g)
    have a : action F N g f = f := by
      rw [← R.full_apply,MonoidHom.mem_ker.mp hg]
      exact eq
    exact (congrArg (fun u : Characters N => u (.ofMul (conjugate N g n))) a.symm).trans
      (action_apply g f n)
  apply h.2.trans
  apply compare
  rwa [Submodule.ker_mkQ]

end
end ACSP.Hurwitz.Hecke
