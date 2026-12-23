import ACSP.DihedralModels

/-! # The omitted-place part of the metaplectic kernel theorem

We use the vanishing statement only when the quaternion algebra splits at
the omitted place. This ensures that the local group is isotropic.
-/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Filter FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section

/-- Prasad–Rapinchuk, Main Theorem, with the infinite places and one
split finite place omitted. The quotient removes the entire local factor. -/
def OmittedSplit (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D), B.definite →
    ∀ (n : ℕ) (d : Fin 3 ⊕ Fin n → Fˣ) (v : HeightOneSpectrum (𝓞 F)),
      Nonempty (B.completed v ≃ₐ[v.adicCompletion F] Matrix (Fin 2) (Fin 2) (v.adicCompletion F)) →
      TrivialAway (FiniteIsometries.diagonal B d) v

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]

theorem OmittedSplit.almost (h : OmittedSplit F) (B : QuaternionModel F D) (hd : B.definite)
    (n : ℕ) (d : Fin 3 ⊕ Fin n → Fˣ) :
    ∀ᶠ v in cofinite, AtOdd.degreeOne v → TrivialAway (FiniteIsometries.diagonal B d) v := by
  filter_upwards [splittings B] with v s
  exact fun _ => h B hd n d v ⟨s.some.δ⟩

end
end ACSP.Arithmetic.Dihedral
