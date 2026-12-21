import ACSP.TwistNonvanishing

/-! # Frobenius existence from finite limits at one -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

open IntermediateField Polynomial FiniteIdeles

/-- Only finiteness of the nontrivial limits is required. -/
def FiniteLimits : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    Irreducible (Polynomial.cyclotomic p K) → ∀ χ : DirichletCharacter ℂ p,
      χ ≠ 1 → ∃ z : ℂ, Tendsto (twist (normChar K χ)) (𝓝[>] 1) (𝓝 z)

theorem FiniteLimits.regular (h : FiniteLimits) : NormTwists := by
  intro F _ _ q hq irr
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) q
  let L := F⟮x⟯
  have : FiniteDimensional F L := adjoin.finiteDimensional (Algebra.IsSeparable.isIntegral F x)
  have : NumberField L := NumberField.of_module_finite F L
  have eq : aeval x (Polynomial.cyclotomic q F) = 0 := by
    rw [aeval_def,← eval_map,map_cyclotomic]
    exact IsPrimitiveRoot.isRoot_cyclotomic hq.out.pos hx
  have deg : Module.finrank F L = q-1 := by
    unfold L
    rw [IntermediateField.adjoin.finrank (Algebra.IsSeparable.isIntegral F x),
      ← minpoly.eq_of_irreducible_of_monic irr eq (Polynomial.cyclotomic.monic q F),
      natDegree_cyclotomic,Nat.totient_prime hq.out]
  let y : L := ⟨x,mem_adjoin_simple_self F x⟩
  have hy : IsPrimitiveRoot y q := (IsPrimitiveRoot.map_iff_of_injective
    (ζ := y) L.val.injective).mp hx
  exact nonvanishing deg hy (h F q irr)

theorem FiniteLimits.progressions (h : FiniteLimits) : PrimeProgressions :=
  h.regular.progressions

theorem FiniteLimits.prescribed (h : FiniteLimits) {H : Type} [Group H] [Finite H]
    (π : Galois K →* H) (op : IsOpen (π.ker : Set (Galois K))) (g : Galois K)
    (b : ℕ) :
    ∃ v : Pl, b < v.asIdeal.absNorm ∧ ∃ t, IsConj t (frobeniusAt v) ∧ π t = π g :=
  Progression.prescribed h.progressions π op g b

end
end ACSP.PrimeSeries
