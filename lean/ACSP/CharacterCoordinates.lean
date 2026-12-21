import ACSP.CharacterTransfer
import ACSP.RationalCoordinates
import ACSP.Transgression

/-! # Testing characters before the choice of rational coordinates -/
namespace ACSP.Arithmetic
open Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R S G : Type} [Group R] [Group S] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    (ρ : R →* G) (U : OpenSubgroup G) (cp : IsCompact (U : Set G))
    (α : S ≃* R) {k : Type} [Field k]

include cp in
theorem invariant_in_coordinates (zero : invariantCharacters ρ U k) :
    invariantCharacters (ρ.comp α.toMonoidHom) U k := by
  obtain ⟨e,h⟩ := change_completion ρ U cp α
  apply Detection.descend_invariants (p := p (ρ.comp α.toMonoidHom) U) (q := p ρ U)
    (f := e.symm.toMonoidHom) (η := MonoidHom.id G) e.symm.continuous e.symm.surjective
    Function.injective_id _ zero
  intro x
  exact (h (e.symm x)).symm.trans (congrArg (p ρ U) (e.apply_symm_apply x))

theorem abelianization_of_invariants [Group.IsPerfect R]
    {M : Type*} (δ : Transgression (p ρ U) M) (size : Nat.card M = 2)
    (test : ∀ (ℓ : ℕ) [Fact ℓ.Prime], invariantCharacters ρ U (OddDivision.Coeff ℓ)) :
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have := compact_kernel ρ U cp
  have := open_basis (p ρ U).ker
  have dense := rational_dense ρ (cosetAction ρ U)
  obtain ⟨e,_⟩ := abelianization_from_circle (j ρ U) dense (δ.count (j ρ U) dense size)
    (by
      intro ℓ hl
      have : Fact ℓ.Prime := ⟨hl⟩
      exact ⟨OddDivision.Coeff ℓ,inferInstance,inferInstance,test ℓ⟩)
  let iso := (abEquiv (kernelEquiv ρ U cp)).trans e
  exact ⟨⟨iso⟩,Finite.of_injective iso iso.injective⟩

end
end ACSP.Arithmetic
