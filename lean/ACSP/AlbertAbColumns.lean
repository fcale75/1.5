import ACSP.AlbertAbCharacters

/-! # Passing from row to column isometries on a selected subplane -/
namespace ACSP.Cayley.Composition.Subplane
open Arithmetic Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Double Kernel
attribute [local instance] ring PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F V K : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    {M : Composition F V} [NontriviallyNormedField K] {σ : F →+* K}
    (P : Subplane M σ) (d : Fˣ)

variable {w : HeightOneSpectrum (𝓞 F)} (R : Subplane M (algebraMap F (w.adicCompletion F)))

variable [IsTotallyReal F] {ξ : F →+* ℝ}

set_option maxHeartbeats 1200000 in
theorem abelian_plane_characters (odd : (2 : 𝓞 F) ∉ w.asIdeal)
    (hd : R.toPair.model.definite) (neg : ξ d.val < 0)
    (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    {norm : R.toPair.model.NormTheorem}
    (input : AlbertPlaneAb d ξ (R.odd_at odd) norm)
    (U : OpenSubgroup (R.finiteGroups d).H) (cp : IsCompact (U : Set (R.finiteGroups d).H)) :
    DenseRange (R.columns d) ∧ ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      invariantCharacters ((R.columns d).comp (columnEquiv R.toPair.model d).toMonoidHom) U k := by
  have : CharZero R.algebra :=
    (RingHom.charZero_iff (algebraMap F R.algebra).injective).mp inferInstance
  obtain ⟨dense,inv⟩ := input.characters hd neg other U cp
  rw [R.rows]
  exact ⟨change_dense _ (columnEquiv R.toPair.model d).symm dense,inv⟩

end
end ACSP.Cayley.Composition.Subplane

