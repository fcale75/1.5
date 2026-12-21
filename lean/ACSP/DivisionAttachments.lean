import ACSP.DivisionTwist
import ACSP.DivisionCuspidal

/-! # The cuspidal input at an odd division place

Use the global Galois representation itself on wild inertia. There
is no second representation or determinant character to supply.
-/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset Weil
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {R : Reciprocity F}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
local notation "K₂" => PadicAlgCl 2
local notation "Pl" => HeightOneSpectrum (𝓞 F)

def DepthAtDivision (N : Norms (F := F) L) (R : Reciprocity F) (Γ : Subgroup L.H)
    (p : Pl) (r : L.Place Dˣ) {V : OpenSubgroup L.H} [Fintype (Classes Γ V.toSubgroup)]
    (cv : IsCompact (V : Set L.H)) (div : DivisionLevel r.factor V.toSubgroup)
    (u : WildReciprocity R r.v) : Prop :=
  ∀ (a : N.primes V p r.v → K₂) (W : Submodule K₂ (Classes Γ V.toSubgroup → K₂)),
    W ≤ cuspSpace N Γ cv a → W ≠ ⊥ →
    Stable (localAction Γ K₂ div.normalizes) W →
    (∀ Z ≤ W, Stable (localAction Γ K₂ div.normalizes) Z → Z ≠ ⊥ → Z = W) →
    ∃ ρ : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      R.inertia p ≤ ρ.ker ∧ (∀ q, a q = (ρ (R.frob q.val)).val.trace) ∧
      u.OneTwist ρ (localAction Γ K₂ div.normalizes) W (r.localNorm N)

variable {q : ℕ} {u : WildReciprocity R r.v}

theorem DepthAtDivision.constituents [IsUltrametricDist D] [Fintype (Classes Γ V.toSubgroup)]
    {cv : IsCompact (V : Set L.H)} {div : DivisionLevel r.factor V.toSubgroup}
    (h : DepthAtDivision N R Γ p r cv div u)
    (prime : q.Prime) (odd : Odd q) (over : (q : 𝓞 F) ∈ r.v.asIdeal)
    (small : ‖(q:D)‖ < 1) :
    DivisionConstituents N R Γ p r cv div u.units := by
  intro a W sub ne stable irr
  obtain ⟨ρ,ct,unr,tr,test⟩ := h a W sub ne stable irr
  have lc := R.smooth_at_odd prime odd over ρ ct
  have : CompactSpace (R.wild r.v) := isCompact_iff_compactSpace.mp (R.closed r.v).isCompact
  obtain ⟨δ,sm,det⟩ := u.determinant ρ ct lc
  refine ⟨ρ,ct,unr,tr,ρ.comp (R.wild r.v).subtype,lc.range_finite.to_subtype,
    fun _ => rfl,δ,sm,det,?_⟩
  intro χ _ killed
  obtain ⟨y,hy,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have cn : Continuous (r.localNorm N) := (N.ct r.v).comp r.chart.continuous
  exact ⟨y,hy,nz,fun d hd => test.fixed prime over small cn stable irr (χ := χ) killed hy hd⟩

variable {t : ℕ} [Fact t.Prime] {s : Split N ℚ_[t]}

def Split.DivisionDepth (s : Split N ℚ_[t]) (R : Reciprocity F) (Γ : Subgroup L.H)
    (r : L.Place Dˣ) (u : WildReciprocity R r.v) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H)),
    (∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ V) →
    ∀ (div : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes Γ V.toSubgroup)],
      DepthAtDivision N R Γ s.v r cv div u

theorem Split.DivisionDepth.forms [IsUltrametricDist D] (h : s.DivisionDepth R Γ r u)
    (prime : q.Prime) (odd : Odd q) (over : (q : 𝓞 F) ∈ r.v.asIdeal)
    (small : ‖(q:D)‖ < 1) : s.DivisionForms R Γ r := by
  intro V cv full div _
  exact ⟨u.units,(h V cv full div).constituents prime odd over small⟩

end
end ACSP.LocalGroups
