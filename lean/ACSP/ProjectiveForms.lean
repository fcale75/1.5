import ACSP.ProjectiveDivision

/-! # From the projective comparison to arbitrary levels -/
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
variable [Fintype (Classes Γ V.toSubgroup)]
    (cv : IsCompact (V : Set L.H)) (div : DivisionLevel r.factor V.toSubgroup)
local notation "ω" => localAction Γ K₂ div.normalizes


variable {cv div} {recip : R.wild r.v →* (r.v.adicCompletion F)ˣ}

theorem ProjectiveConstituents.forms [IsUltrametricDist D] (h : ProjectiveConstituents N R Γ p r cv div)
    {q : ℕ} (prime : q.Prime) (odd : Odd q) (over : (q : 𝓞 F) ∈ r.v.asIdeal)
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
  exact fun f hf => Submodule.subset_span (h.attached prime odd over recip a W sub ne stable irr f hf)

variable {t : ℕ} [Fact t.Prime] {s : Split N ℚ_[t]}

def Split.ProjectiveForms (s : Split N ℚ_[t]) (R : Reciprocity F) (Γ : Subgroup L.H)
    (r : L.Place Dˣ) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H)),
    (∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ V) →
    ∀ (div : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes Γ V.toSubgroup)],
      ProjectiveConstituents N R Γ s.v r cv div

theorem Split.ProjectiveForms.cuspidal [IsUltrametricDist D]
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    (P : Points B N) (forms : s.ProjectiveForms R P.diagonal.range r)
    {q : ℕ} (prime : q.Prime) (odd : Odd q) (over : (q : 𝓞 F) ∈ r.v.asIdeal)
    (ne : r.v ≠ s.v) (hp : AwayFromTwo s.v) (ct : Continuous s.field.symm)
    (hd : B.definite) (norm : B.NormTheorem)
    (compact : CompactSpace (N.ν.ker ⧸ P.normOne.range))
    (ord : N.StandardAlmostEverywhere) (ab : AbelianInput R) :
    s.CuspidalAt R P.diagonal.range r ν S := by
  intro U cp full _
  obtain ⟨V,h,cv,div⟩ := r.refine_division cp
  have fullV : ∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ V :=
    fun g hg => h.away _ (full g hg) (r.disjoint s.toPlace ne g)
  have := P.finite_at_level compact hd norm V s.v
  let _ := Fintype.ofFinite (Classes P.diagonal.range V.toSubgroup)
  have localForms := forms V cv fullV div
  -- The comparison holds for every map, so this choice carries no arithmetic data.
  let recip : R.wild r.v →* (r.v.adicCompletion F)ˣ := 1
  have chars : ∀ f ∈ normForms N P.diagonal.range V K₂, Attached N R s.v r ν S cv recip f := by
    rintro f ⟨χ,hχ⟩
    exact hχ.attached P hd norm ab hp (s.units ct fullV) (LocalNormMap.division _)
  obtain ⟨E⟩ := localForms.forms prime odd over (squareFactors_range B P.diagonal) chars
  exact ⟨E.recip,fun f nz _ a eig => h.descend ord cp E f nz a eig⟩

end
end ACSP.LocalGroups

