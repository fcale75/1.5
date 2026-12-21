import ACSP.WildConstituent
import ACSP.DegreeOneExistence

/-! # Normalized Satake polynomials at almost every place -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)


open ClassSet.Neighbor

open LocalInertia


open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd

variable {X : Type} [AddCommGroup X] [Module ℂ X] {σ : L.H →* X ≃ₗ[ℂ] X}

include J in
theorem NormalizedSatake.cofinite_unique [Nontrivial X] (sm : Smooth σ) (ad : Admissible σ)
    (ir : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤) (p : Pl) :
    ∀ᶠ v : Pl in cofinite, v ≠ p ∧ AwayFromTwo v ∧
      ∃! P, NormalizedSatake Z.norms σ v P := by
  obtain ⟨x,nx⟩ := exists_ne (0 : X)
  let box : L.Box := ⟨L.K,fun w => isCompact_iff_compactSpace.mpr (L.compact w),
    Eventually.of_forall (fun _ => rfl)⟩
  let _ : MulAction L.H X := MulAction.compHom X σ
  let H : OpenSubgroup L.H := ⟨MulAction.stabilizer L.H x,(sm x).isOpen_fiber x⟩
  let W := box.level ⊓ H
  have cp : IsCompact (W : Set L.H) :=
    box.level_compact.of_isClosed_subset W.isClosed (fun _ h => h.1)
  have h := Norms.good_cofinite (N := Z.norms) Z.ordinary cp p p
  filter_upwards [h] with v hv
  have good : Z.norms.Good W p p v := hv
  exact ⟨good.first,good.odd,(NormalizedSatake.existsUnique_iff J good.odd sm ad ir).mpr
    ⟨good.split,x,nx,fun g hg => (good.full.incl g hg).2⟩⟩

end
end ACSP.LocalGroups
