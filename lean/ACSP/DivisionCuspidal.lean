import ACSP.DivisionDescent
import ACSP.CuspidalParameters

/-! # From irreducible constituents at one place to arbitrary compact open levels -/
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


variable {t : ℕ} [Fact t.Prime] {s : Split N ℚ_[t]}

def Split.DivisionForms (s : Split N ℚ_[t]) (R : Reciprocity F) (Γ : Subgroup L.H)
    (r : L.Place Dˣ) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H)),
    (∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ V) →
    ∀ (div : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes Γ V.toSubgroup)],
    ∃ recip : R.wild r.v →* (r.v.adicCompletion F)ˣ,
      DivisionConstituents N R Γ s.v r cv div recip

theorem Split.DivisionForms.cuspidal [IsUltrametricDist D]
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    (P : Points B N) (forms : s.DivisionForms R P.diagonal.range r)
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
  obtain ⟨recip,localForms⟩ := forms V cv fullV div
  have chars : ∀ f ∈ normForms N P.diagonal.range V K₂, Attached N R s.v r ν S cv recip f := by
    rintro f ⟨χ,hχ⟩
    exact hχ.attached P hd norm ab hp (s.units ct fullV) (LocalNormMap.division _)
  obtain ⟨E⟩ := localForms.forms (squareFactors_range B P.diagonal) chars
  exact ⟨E.recip,fun f nz _ a eig => h.descend ord cp E f nz a eig⟩

end
end ACSP.LocalGroups
