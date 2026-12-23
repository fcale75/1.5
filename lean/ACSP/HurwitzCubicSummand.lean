import ACSP.HurwitzDimensionBound

/-!
# Passing from the twisted rank to the untwisted finite action

On the summand of characters the cubic action is inverse to the
twist on the coefficients. The identity on conjugated arguments
below records that sign. The group G acts without a twist.
-/
namespace ACSP.Hurwitz.FixedLine
open Module Words CentralRestriction LevelCharacters
noncomputable section
variable {G k Y M : Type} [Group G] [Field k]
    [AddCommGroup Y] [Module k Y] [AddCommGroup M] [Module k M]
    (α : G →* Y ≃ₗ[k] Y) (ρ : G →* M ≃ₗ[k] M)
    {V : Rep.{0} k H} {N : Subgroup H} [N.Normal]

structure Summand (V : Rep.{0} k H) (N : Subgroup H) [N.Normal] where
  p : H →* G
  χ : H → k
  i : M →ₗ[k] N → k
  inj : Function.Injective i
  add : ∀ m x y, i m (x*y) = i m x + i m y
  action : ∀ g m n, i (ρ (p g) m) (conjugate N g n) = χ g * i m n
  j : Y ≃ₗ[k] V
  twist : ∀ g y, V.ρ g (j y) = χ g • j (α (p g) y)

variable (S : Summand α ρ V N)

def asMap (f : Dual k Y →ₗ[k] M) (hf : Intertwines α ρ f) : maps V N :=
  ⟨S.i.comp (f.comp S.j.toLinearMap.dualMap),by
    constructor
    · intro l x y
      exact S.add _ x y
    intro l g n
    have e : S.j.toLinearMap.dualMap ((V.ρ g).dualMap l) =
        S.χ g • pull α (S.p g) (S.j.toLinearMap.dualMap l) := by
      ext y
      change l (V.ρ g (S.j y)) = S.χ g • l (S.j (α (S.p g) y))
      rw [S.twist,map_smul]
    simp only [LinearMap.comp_apply,e,map_smul,Pi.smul_apply,smul_eq_mul]
    exact (congrArg (fun m => S.i m (conjugate N g n))
      (hf (S.p g) (S.j.toLinearMap.dualMap l)).symm).trans (S.action _ _ _)⟩

theorem range_asMap (f : Dual k Y →ₗ[k] M) (hf : Intertwines α ρ f) :
    (asMap α ρ S f hf).val.range = f.range.map S.i := by
  change (S.i.comp (f.comp S.j.toLinearMap.dualMap)).range = _
  rw [LinearMap.range_comp,LinearMap.range_comp,LinearMap.range_eq_top.mpr
    (LinearMap.dualMap_surjective_of_injective S.j.injective),Submodule.map_top]

theorem nonzero_asMap (f : Dual k Y →ₗ[k] M) (hf : Intertwines α ρ f) (nf : f ≠ 0) :
    asMap α ρ S f hf ≠ 0 := by
  intro zero
  have e := range_asMap α ρ S f hf
  rw [zero] at e
  apply nf
  apply LinearMap.range_eq_bot.mp
  apply Submodule.map_injective_of_injective S.inj
  rw [← e,Submodule.map_bot]
  exact LinearMap.range_zero

include S in
theorem exclude_summand (zero : Subsingleton (maps V N)) : Excluded α ρ := by
  intro f hf
  by_contra nf
  exact nonzero_asMap α ρ S f hf nf (zero.elim _ _)

include S in
theorem unique_summand [FiniteDimensional k V] (one : finrank k (maps V N) = 1) :
    UniqueImage α ρ := by
  intro f h hf hh nf nh
  apply Submodule.map_injective_of_injective S.inj
  rw [← range_asMap α ρ S f hf,← range_asMap α ρ S h hh]
  rw [← (characterDual V N).finrank_eq] at one
  exact unique_image one _ _ (nonzero_asMap α ρ S f hf nf) (nonzero_asMap α ρ S h hh nh)

end
end ACSP.Hurwitz.FixedLine
