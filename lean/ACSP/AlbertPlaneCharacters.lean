import ACSP.OddPlaneCharacters
import ACSP.SelectPlane
import ACSP.AdelicBox

/-!
# Arithmetic of a quaternionic plane in the Albert algebra

The local condition defining a subplane supplies the ramified prime
required for the odd case. Use its actual finite adelic isometry
group. Intersecting with the inverse image of the given level in
the Albert group gives a suitable compact open subgroup.
-/
namespace ACSP.LocalGroups
open Filter
variable {ι A : Type} [Group A] [TopologicalSpace A]
    (L : LocalGroups ι)

theorem level_under (η : L.H →* A) (ct : Continuous η) (U : OpenSubgroup A) :
    ∃ W : OpenSubgroup L.H, IsCompact (W : Set L.H) ∧ ∀ g ∈ W, η g ∈ U := by
  let B : Box L := ⟨L.K,fun v => isCompact_iff_compactSpace.mpr (L.compact v),
    Eventually.of_forall (fun _ => rfl)⟩
  let V := OpenSubgroup.comap η ct U
  exact ⟨B.level ⊓ V,B.level_compact.inter_right V.isClosed,fun _ h => h.2⟩

end ACSP.LocalGroups

namespace ACSP.Cayley.Composition.Subplane
open Arithmetic Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Double Kernel
attribute [local instance] ring PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F V K : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    {M : Composition F V} [NontriviallyNormedField K] {σ : F →+* K}
    (P : Subplane M σ) (d : Fˣ)

abbrev finiteGroups := FiniteIsometries.groups P.toPair.model (rowWeights d)

def columns : isometries (gram (D := P.algebra) (d:F)) →* (P.finiteGroups d).H :=
  (FiniteIsometries.diagonal P.toPair.model (rowWeights d)).comp
    (columnEquiv P.toPair.model d).symm.toMonoidHom

theorem rows : (P.columns d).comp (columnEquiv P.toPair.model d).toMonoidHom =
    FiniteIsometries.diagonal P.toPair.model (rowWeights d) := by
  ext g : 1
  simp [columns]

variable {w : HeightOneSpectrum (𝓞 F)} (R : Subplane M (algebraMap F (w.adicCompletion F)))

def odd_at (odd : (2 : 𝓞 F) ∉ w.asIdeal) : RamifiedPrime R.toPair.model :=
  ⟨w,odd,R.division⟩

variable [IsTotallyReal F] {ξ : F →+* ℝ}

set_option maxHeartbeats 1200000 in
theorem plane_characters (odd : (2 : 𝓞 F) ∉ w.asIdeal)
    (hd : R.toPair.model.definite) (neg : ξ d.val < 0)
    (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    {norm : R.toPair.model.NormTheorem}
    (input : OddPlaneInput d ξ (R.odd_at odd) norm)
    (U : OpenSubgroup (R.finiteGroups d).H) (cp : IsCompact (U : Set (R.finiteGroups d).H)) :
    DenseRange (R.columns d) ∧ ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      invariantCharacters ((R.columns d).comp (columnEquiv R.toPair.model d).toMonoidHom) U k := by
  have : CharZero R.algebra :=
    (RingHom.charZero_iff (algebraMap F R.algebra).injective).mp inferInstance
  obtain ⟨dense,inv⟩ := odd_plane_characters hd neg other input U cp
  rw [R.rows]
  exact ⟨change_dense _ (columnEquiv R.toPair.model d).symm dense,inv⟩

end
end ACSP.Cayley.Composition.Subplane
