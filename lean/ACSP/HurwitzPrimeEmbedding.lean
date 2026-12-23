import ACSP.HurwitzPrimeGenerator

/-! # Realization at a rational odd prime -/
namespace ACSP.Hurwitz.Arithmetic
open NumberField IsDedekindDomain HeightOneSpectrum Module
open LevelSpace Words Sp Sp.Parameter.Depth
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology

variable (p : ℕ) [Fact p.Prime]
local notation "v₀" => primeAt p
local notation "K₀" => HeightOneSpectrum.adicCompletion ℚ (v₀)
local notation "O₀" => HeightOneSpectrum.adicCompletionIntegers ℚ (v₀)
local notation "u₀" => primeUnit p
local notation "m₀" => generator_mem (v₀) (primeUnit_value p)
variable {S G : Type} [Group S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] {δ : S →* G} {U : OpenSubgroup G}
    (D : Tower δ U (Fin 3) ((primeAt p).adicCompletionIntegers ℚ).toSubring)
    (gen : ACSP.Arithmetic.Generated δ)
variable {N : Subgroup H} [N.Normal] {J : Type} [Group J]
    {R : Reduction N J} {C : FiniteModel.CentralQuotient (ZMod p) J}
    {L : LinearLift R C}

include gen in
theorem prime_embedding (large : 2 < p)
    (M : FirstReduction L D (m₀)) :
    Nonempty (FirstEmbedding R (D.representation BinaryClosure)
      (fixedSpace (O₀).toSubring ((u₀).val^1) (D.representation BinaryClosure))) := by
  have := ACSP.Arithmetic.Generated.fg δ U D.compact gen
  have nz : (p : BinaryClosure) ≠ 0 :=
    CharP.cast_ne_zero_of_ne_of_prime BinaryClosure Fact.out (ne_of_lt large)
  have lt : Valued.v (u₀).val < 1 := by
    rw [primeUnit_value,← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
    decide
  apply M.first_embedding nz (Valued.toNormedField.norm_lt_one_iff.mpr lt)
  have e : (⟨(u₀).val,m₀⟩ : (O₀).toSubring) = p := Subtype.ext rfl
  rw [e]

end
end ACSP.Hurwitz.Arithmetic
