import ACSP.OctonionGramRank
import ACSP.AlbertNormTopology
import ACSP.SquareClasses

/-! # Perturbing an octonion while keeping finitely many open conditions -/
namespace ACSP.Cayley.Composition
open Module Double Filter Topology
noncomputable section
variable {K O : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedEntries O] [NormedSpace K O] [StarRing O] [IsScalarTower K O O]
    [SMulCommClass K O O] [FiniteDimensional K O] [Nontrivial O] (M : Composition K O)
local notation "q" => M.polarPure

omit [CompleteSpace K] [StarRing O] [IsScalarTower K O O] [SMulCommClass K O O]
  [FiniteDimensional K O] [Nontrivial O] in
theorem perturb_quadratic (f : O → K) (good : ∃ t, f t ≠ 0)
    (eq : ∀ (x y : O) (a : K), f (x + a • y) + f (x - a • y) = 2*f x + 2*a^2*f y)
    {x : O} {p : O → Prop} (h : ∀ᶠ y in 𝓝 x, p y) : ∃ y, p y ∧ f y ≠ 0 := by
  by_contra! bad
  obtain ⟨t,nt⟩ := good
  have plus : Tendsto (fun a : K => x + a • t) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (show Continuous (fun a : K => x + a • t) by fun_prop).continuousWithinAt
      (x := 0) (s := ({0} : Set K)ᶜ) |>.tendsto
  have minus : Tendsto (fun a : K => x - a • t) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (show Continuous (fun a : K => x - a • t) by fun_prop).continuousWithinAt
      (x := 0) (s := ({0} : Set K)ᶜ) |>.tendsto
  have ne : ∀ᶠ a : K in 𝓝[≠] (0 : K), a ≠ 0 := self_mem_nhdsWithin
  obtain ⟨a,na,hp,hm⟩ := (ne.and ((plus.eventually h).and (minus.eventually h))).exists
  have nz : a ≠ 0 := na
  have z := eq x t a
  rw [bad _ hp,bad _ hm,bad x h.self_of_nhds,mul_zero,zero_add,zero_add] at z
  exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ nz)) nt z.symm

theorem gram_continuous (x : O) : Continuous (M.pureGram x) := by
  have c : Continuous (fun y => q y y) := by
    simp_rw [M.polar_self]
    exact M.norm_continuous.comp M.imaginary.continuous_of_finiteDimensional
  exact (continuous_const.mul c).sub ((q x).continuous_of_finiteDimensional.pow 2)

omit [CompleteSpace K] [FiniteDimensional K O] in
theorem polar_parallelogram (x y : O) (a : K) :
    q (x + a • y) (x + a • y) + q (x - a • y) (x - a • y) =
      2 * q x x + 2*a^2 * q y y := by
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul]
  ring

omit [CompleteSpace K] [FiniteDimensional K O] in
theorem gram_parallelogram (u x y : O) (a : K) :
    M.pureGram u (x + a • y) + M.pureGram u (x - a • y) =
      2 * M.pureGram u x + 2*a^2 * M.pureGram u y := by
  simp only [pureGram,map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul]
  ring

end
end ACSP.Cayley.Composition
