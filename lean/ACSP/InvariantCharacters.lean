import ACSP.InvariantLine
import ACSP.HigherRankCSP

/-!
# Proposition 3.1 for the arithmetic completion

The same sign spans the invariants for every field of characteristic two
and identifies the abelianization if all the quotients vanish. The local
fixed-vector assertion, HigherRank.fixed, uses only the hypotheses after
inverting the chosen place.
-/
namespace ACSP.Arithmetic
open Topology Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G] [Group.IsPerfect R]
    (ρ : R →* G) (U : OpenSubgroup G)
local notation "E" => GroupOf ρ U
local notation "C" => MonoidHom.ker (p ρ U)

theorem invariant_characters (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (size : Nat.card (MeasurableMeta ρ) = 2) :
    ∃ (κ : C →* Multiplicative (ZMod 2)) (ct : Continuous κ), Function.Surjective κ ∧
      (∀ (g : E) x, κ (g • x) = κ x) ∧
      (∀ (k : Type) [Field k], (2:k) ≠ 0 → invariants E C k = ⊥) ∧
      (∀ (k : Type) [Field k] [CharP k 2], signCharacter k κ ct ≠ 0 ∧
        invariants E C k = Submodule.span k {signCharacter k κ ct}) ∧
      ((∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ), ∀ x : X E C k, x = 0) →
        ∃ e : Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2, ∀ x : (congruence ρ U cp).ker,
          e (Additive.ofMul (Kernel.q _ x)) = (κ (kernelEquiv ρ U cp x)).toAdd) := by
  obtain ⟨κ,c,s,i,m⟩ := invariant_sign (invariant_count ρ U cp dense size)
  refine ⟨κ,c,s,i,fun k _ => m.odd k,fun k _ _ => ⟨sign_nonzero k c s,m.line k c s i⟩,?_⟩
  intro vanish
  have := compact_kernel ρ U cp
  have := open_basis C
  obtain ⟨e,h⟩ := iso_of_vanishing (j ρ U) (rational_dense _ _) κ c s m vanish
  exact ⟨(abEquiv (kernelEquiv ρ U cp)).trans e,fun x => h _⟩

end
end ACSP.Arithmetic
