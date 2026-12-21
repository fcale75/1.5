import ACSP.PrimeInvariance
import ACSP.AbelianCharacters

/-! # Every conjugation acts trivially on an abelianization of order two -/
namespace ACSP.Arithmetic
open Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Kernel.action

theorem prime_of_order_two {R G : Type} [Group R] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {ρ : R →* G} {U : OpenSubgroup G} (cp : IsCompact (U : Set G))
    (perf : Group.IsPerfect R) (dense : DenseRange ρ)
    (ab : Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) : PrimeInvariance ρ U := by
  let e := (abEquiv (kernelEquiv ρ U cp)).symm.trans ab
  have fixed (g : GroupOf ρ U) (y : Ab (p ρ U).ker) : g • y = y := by
    by_cases hy : y = 0
    · rw [hy,smul_zero]
    have nz : g • y ≠ 0 := by
      intro eq
      exact hy (by rw [← inv_smul_smul g y,eq,smul_zero])
    have unique : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b := by decide
    apply e.injective
    exact unique _ _ (fun h => nz (e.injective (h.trans (map_zero e).symm)))
      (fun h => hy (e.injective (h.trans (map_zero e).symm)))
  refine ⟨perf,dense,?_⟩
  intro ℓ hl x
  obtain ⟨f,rfl⟩ := (invariants (GroupOf ρ U) (p ρ U).ker (ZMod ℓ)).mkQ_surjective x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro g
  apply Subtype.ext
  funext c
  rw [onV_apply,← onAb_apply f,← onAb_apply f c]
  have eq : q _ (g⁻¹ • c) = q _ c := by
    apply Additive.ofMul.injective
    rw [← smul_q, fixed]
  rw [eq]

end ACSP.Arithmetic
