import ACSP.CuspidalConductor
import ACSP.TransferredHeckeData

/-! # A numerical comparison at an odd place

The realization used for the Swan conductor may be chosen independently
of the one realizing the good Euler polynomials. -/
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



open LocalInertia

variable {v : HeightOneSpectrum (𝓞 F)} (h : HeckeDataAt v) (e : K₂ ≃+* ℂ)

/-- No choice of an isomorphism on inertia or identification of monodromy
is included in this comparison. -/
def HeckeDataAt.swanBound : Prop :=
  ∃ σ : Galois F →* GL (Fin 2) K₂,
    (∀ i j, Continuous (fun g => (σ g).val i j)) ∧
    (∀ᶠ q in cofinite, e (σ ((R).frob q)).val.trace = h.a q) ∧
    ∃ s, Swan (σ.comp ((R).decomposition v)) s ∧ h.localData.conductor ≤ 2 + s

variable {h e} {ρ σ : Galois F →* GL (Fin 2) K₂}

/-- Either the full Artin comparison or just the Swan comparison suffices. -/
theorem HeckeDataAt.swanBound.of_artin
    (ct : ∀ i j, Continuous (fun g => (σ g).val i j))
    (tr : ∀ᶠ q in cofinite, e (σ ((R).frob q)).val.trace = h.a q)
    {a : ℕ} (art : ArtinAt v σ a) (le : h.localData.conductor ≤ a) :
    h.swanBound e := by
  obtain ⟨s,sw,eq⟩ := art
  exact ⟨σ,ct,tr,s,sw,by omega⟩

theorem HeckeDataAt.swanBound.of_swan
    (ct : ∀ i j, Continuous (fun g => (σ g).val i j))
    (tr : ∀ᶠ q in cofinite, e (σ ((R).frob q)).val.trace = h.a q)
    {s : ℕ} (sw : Swan (σ.comp ((R).decomposition v)) s) (le : h.localData.swan ≤ s) :
    h.swanBound e := by
  exact ⟨σ,ct,tr,s,sw,by unfold InertialData.conductor; omega⟩

theorem HeckeDataAt.atGood.conductor_le_two {p₀ : ℕ}
    (prime : p₀.Prime) (odd : Odd p₀) (over : (p₀ : 𝓞 F) ∈ v.asIdeal)
    (good : h.atGood e ρ) (bound : h.swanBound e) (tame : (R).wild v ≤ ρ.ker) :
    h.localData.conductor ≤ 2 := by
  obtain ⟨σ,ct,tr,s,sw,le⟩ := bound
  have agree : ∀ᶠ q in cofinite, (σ ((R).frob q)).val.trace = (ρ ((R).frob q)).val.trace := by
    filter_upwards [tr,h.almost] with q ht hq
    exact e.injective (ht.trans (good.values hq).1.symm)
  have kill := tame_of_traces prime odd over good.1 ct agree tame
  have zero : s = 0 := sw.zero _ fun g hg =>
    MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp (kill ⟨g,hg,rfl⟩))
  simpa only [zero,add_zero] using le

end
end ACSP.LocalGroups
