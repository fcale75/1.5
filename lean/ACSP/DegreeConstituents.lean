import ACSP.DegreeComparison
import ACSP.DimensionConstituents

/-! # The dimension of the division group constituent from the formal degree -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset Weil
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
local notation "K₂" => PadicAlgCl 2
local notation "Pl" => HeightOneSpectrum (𝓞 F)

variable [Fintype (Classes Γ V.toSubgroup)]
    (cv : IsCompact (V : Set L.H)) (div : DivisionLevel r.factor V.toSubgroup)

def DegreeConstituents (N : Norms (F := F) L) (Γ : Subgroup L.H)
    (p : Pl) (r : L.Place Dˣ) {V : OpenSubgroup L.H} [Fintype (Classes Γ V.toSubgroup)]
    (cv : IsCompact (V : Set L.H)) (div : DivisionLevel r.factor V.toSubgroup) : Prop :=
  ∀ (a : N.primes V p r.v → K₂) (W : Submodule K₂ (Classes Γ V.toSubgroup → K₂)),
    W ≤ cuspSpace N Γ cv a → W ≠ ⊥ →
    Stable (localAction Γ K₂ div.normalizes) W →
    (∀ Z ≤ W, Stable (localAction Γ K₂ div.normalizes) Z → Z ≠ ⊥ → Z = W) →
    ∃ ρ : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (QuadraticForms.quadraticReciprocity F).inertia p ≤ ρ.ker ∧ (∀ q, a q = (ρ ((QuadraticForms.quadraticReciprocity F).frob q.val)).val.trace) ∧
      DegreeComparison r.v ρ (Module.finrank K₂ W)

variable {cv div}

theorem DegreeConstituents.dimension {l : ℕ} (prime : l.Prime) (odd : Odd l)
    (over : (l : 𝓞 F) ∈ r.v.asIdeal)
    (h : DegreeConstituents N Γ p r cv div) :
    DimensionConstituents N (QuadraticForms.quadraticReciprocity F) Γ p r cv div := by
  intro a W sub ne st irr
  obtain ⟨ρ,ct,unr,tr,deg⟩ := h a W sub ne st irr
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr ne
  exact ⟨ρ,ct,unr,tr,deg.bound Module.finrank_pos prime odd over ct⟩

end
end ACSP.LocalGroups
