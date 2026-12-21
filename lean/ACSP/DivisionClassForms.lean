import ACSP.DivisionConstituent

/-! # Spanning the class functions using only irreducible local constituents -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset Weil
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {R : Reciprocity F}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {K : Type} [Field K] [CharZero K]
local notation "Y" => Classes Γ V.toSubgroup → K
local notation "K₂" => PadicAlgCl 2
local notation "S" => principalUnits D
local notation "ν" => r.localNorm N
local notation "Pl" => HeightOneSpectrum (𝓞 F)

local notation "C" => Classes Γ V.toSubgroup → K₂
local notation "P" => pullClass Γ V.toSubgroup K₂
variable [Fintype (Classes Γ V.toSubgroup)]
    (cv : IsCompact (V : Set L.H)) (div : DivisionLevel r.factor V.toSubgroup)
local notation "ω" => localAction Γ K₂ div.normalizes


variable {cv div} {recip : R.wild r.v →* (r.v.adicCompletion F)ˣ}

theorem DivisionConstituents.forms (h : DivisionConstituents N R Γ p r cv div recip)
    (sq : SquareFactors Γ)
    (normCharacters : ∀ f ∈ normForms N Γ V K₂, Attached N R p r ν S cv recip f) :
    Nonempty (AutomorphicForms N R Γ p r ν S cv) := by
  let E := {f : C | Attached N R p r ν S cv recip f}
  choose ρ cont unr eigen agreement using fun f : E => f.property
  refine ⟨⟨E,Subtype.val,?_,ρ,cont,unr,eigen,recip,agreement⟩⟩
  rw [Subtype.range_val]
  apply Norms.separate (N := N) (p := p) (r := r.v) cv sq
  · exact fun f hf => Submodule.subset_span (normCharacters f hf)
  intro x _ orth a eig
  have := finite_action (Γ := Γ) (K := K₂) div.normalizes
  suffices le : cuspSpace N Γ cv a ≤ Submodule.span K₂ E from le ⟨orth,eig⟩
  apply finite_constituents (cusp_stable cv a sq div)
  intro W sub stable irr
  by_cases ne : W = ⊥
  · exact ne.le.trans bot_le
  exact fun f hf => Submodule.subset_span (h.attached a W sub ne stable irr f hf)

end
end ACSP.LocalGroups
