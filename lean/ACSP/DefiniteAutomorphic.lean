import ACSP.PrimeCounting
import ACSP.ParityCoordinate
import ACSP.FiniteAutomorphic
import ACSP.ClassicalAtSplit
import ACSP.CompactNormOne

/-! # Finite-dimensional subquotients factor through the reduced norm -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix
open NumberField IsDedekindDomain ClassSet FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {F A K X : Type} [Field F] [NumberField F] [DivisionRing A] [StarRing A] [Algebra F A]
    {B : QuaternionModel F A} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} (J : LocalAlgebras B P)
    [Field K] [CharZero K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    {σ : L.H →* X ≃ₗ[K] X}

theorem LocalAlgebras.finite_factors (hd : B.definite) (norm : B.NormTheorem)
    (M : Occurrence J.points.diagonal.range σ) : P.norms.ν.ker ≤ σ.ker := by
  have := Counting.infinite_primes F
  obtain ⟨v,⟨c⟩⟩ := (splittings B).exists
  let Y : L.Box := ⟨L.K,fun q => isCompact_iff_compactSpace.mpr (L.compact q),
    Eventually.of_forall (fun _ => rfl)⟩
  intro u hu
  exact M.finite_trivial (fun U => J.points.finite_at_level J.compact_normOne hd norm U v)
    Y.level Y.level_compact (AtOdd.approximation J 1 c) (AtOdd.continuous_line J 1 c) ⟨u,hu⟩

end
end ACSP.Arithmetic
