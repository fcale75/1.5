import ACSP.InvariantCharacters
import ACSP.CharacterTransfer

/-! # The conclusion of restriction to quaternionic planes

The metaplectic order enters only in recovering a specific sign.
-/
namespace ACSP.Arithmetic
open Kernel Topology
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

structure PrimeInvariance (ρ : R →* G) (U : OpenSubgroup G) : Prop where
  perfect : Group.IsPerfect R
  dense : DenseRange ρ
  prime : ∀ (ℓ : ℕ) [Fact ℓ.Prime], invariantCharacters ρ U (ZMod ℓ)

variable {ρ : R →* G} {U : OpenSubgroup G} (h : PrimeInvariance ρ U)

theorem PrimeInvariance.vanish (h : PrimeInvariance ρ U) :
    ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ), invariantCharacters ρ U k := by
  intro ℓ hℓ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  exact ⟨ZMod ℓ,inferInstance,inferInstance,h.prime ℓ⟩

variable [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
include h in
theorem PrimeInvariance.sign (cp : IsCompact (U : Set G)) (size : Nat.card (MeasurableMeta ρ) = 2) :
    ∃ κ : (p ρ U).ker →* Multiplicative (ZMod 2), Continuous κ ∧ Function.Surjective κ ∧
      (∀ (g : GroupOf ρ U) x, κ (g • x) = κ x) ∧
      ∃ j : Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2,
        ∀ x : (congruence ρ U cp).ker,
          j (Additive.ofMul (Kernel.q _ x)) = (κ (kernelEquiv ρ U cp x)).toAdd := by
  have := h.perfect
  obtain ⟨κ,ct,sur,inv,_,_,iso⟩ := invariant_characters ρ U cp h.dense size
  exact ⟨κ,ct,sur,inv,iso h.vanish⟩

include h in
theorem PrimeInvariance.order_two (cp : IsCompact (U : Set G)) (size : Nat.card (MeasurableMeta ρ) = 2) :
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  obtain ⟨_,_,_,_,j,_⟩ := h.sign cp size
  exact ⟨⟨j⟩,Finite.of_injective j j.injective⟩

end
end ACSP.Arithmetic
