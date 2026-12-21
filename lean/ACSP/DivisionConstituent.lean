import ACSP.LocalClassEigen

/-! # The classical input for a single irreducible constituent at the division prime -/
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


/-- Global and local parameters of an irreducible summand of a cuspidal
Hecke eigenspace. For a twist of depth zero we require just one vector
fixed under the principal units. -/
def DivisionConstituents (N : Norms (F := F) L) (R : Reciprocity F) (Γ : Subgroup L.H)
    (p : Pl) (r : L.Place Dˣ) {V : OpenSubgroup L.H} [Fintype (Classes Γ V.toSubgroup)]
    (cv : IsCompact (V : Set L.H)) (div : DivisionLevel r.factor V.toSubgroup)
    (recip : R.wild r.v →* (r.v.adicCompletion F)ˣ) : Prop :=
  ∀ (a : N.primes V p r.v → K₂) (W : Submodule K₂ (Classes Γ V.toSubgroup → K₂)),
    W ≤ cuspSpace N Γ cv a → W ≠ ⊥ →
    Stable (localAction Γ K₂ div.normalizes) W →
    (∀ Z ≤ W, Stable (localAction Γ K₂ div.normalizes) Z → Z ≠ ⊥ → Z = W) →
    ∃ ρ : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      R.inertia p ≤ ρ.ker ∧ (∀ q, a q = (ρ (R.frob q.val)).val.trace) ∧
      ∃ σ : R.wild r.v →* GL (Fin 2) K₂, Finite σ.range ∧
        (∀ g, (σ g).val.trace = (ρ g.val).val.trace) ∧
        ∃ δ : (r.v.adicCompletion F)ˣ →* K₂ˣ, IsLocallyConstant δ ∧
          (∀ g, (σ g).val.det = (δ (recip g)).val) ∧
          ∀ χ : (r.v.adicCompletion F)ˣ →* K₂ˣ, IsLocallyConstant χ →
            (∀ g, (χ (recip g)).val • (σ g).val = 1) →
              ∃ y ∈ W, y ≠ 0 ∧ ∀ d ∈ principalUnits D,
                (χ (r.localNorm N d)).val • localAction Γ K₂ div.normalizes d y = y

variable {cv div} {recip : R.wild r.v →* (r.v.adicCompletion F)ˣ}

theorem DivisionConstituents.attached (h : DivisionConstituents N R Γ p r cv div recip)
    (a : N.primes V p r.v → K₂) (W : Submodule K₂ (C))
    (sub : W ≤ cuspSpace N Γ cv a) (ne : W ≠ ⊥) (stable : Stable ω W)
    (irr : ∀ Z ≤ W, Stable ω Z → Z ≠ ⊥ → Z = W) (f : C) (hf : f ∈ W) :
    Attached N R p r ν S cv recip f := by
  obtain ⟨ρ,ct,unr,trace,σ,fin,tr,δ,lc,det,depth⟩ := h a W sub ne stable irr
  refine ⟨ρ,ct,unr,fun q => ?_,?_⟩
  · rw [← trace]
    exact (sub hf).2 q
  apply parameterSpace_le_matching
  refine Submodule.subset_span (Or.inr ⟨W.map P,⟨f,hf,rfl⟩,⟨stable_pull _ stable,
    simple_pull _ irr,?_,σ,fin,δ,lc,det,?_⟩,tr⟩)
  · rintro _ ⟨x,_,rfl⟩
    exact class_smooth V.isOpen x
  intro χ smooth twist
  obtain ⟨y,hy,nz,fixed⟩ := depth χ smooth twist
  refine ⟨P y,⟨y,hy,rfl⟩,fun z => nz (pullClass_injective (z.trans (map_zero P).symm)),?_⟩
  intro d hd
  rw [← action_pull div.normalizes,← map_smul,fixed d hd]

end
end ACSP.LocalGroups
