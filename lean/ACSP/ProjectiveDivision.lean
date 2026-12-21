import ACSP.DivisionAttachments
import ACSP.PrincipalTwist

/-! # Projective compatibility at the odd division place

The only local comparison concerns the existence of a fixed vector
for the principal units of reduced norm one.
-/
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


def ProjectiveConstituents (N : Norms (F := F) L) (R : Reciprocity F) (Γ : Subgroup L.H)
    (p : Pl) (r : L.Place Dˣ) {V : OpenSubgroup L.H} [Fintype (Classes Γ V.toSubgroup)]
    (cv : IsCompact (V : Set L.H)) (div : DivisionLevel r.factor V.toSubgroup) : Prop :=
  ∀ (a : N.primes V p r.v → K₂) (W : Submodule K₂ (Classes Γ V.toSubgroup → K₂)),
    W ≤ cuspSpace N Γ cv a → W ≠ ⊥ →
    Stable (localAction Γ K₂ div.normalizes) W →
    (∀ Z ≤ W, Stable (localAction Γ K₂ div.normalizes) Z → Z ≠ ⊥ → Z = W) →
    ∃ ρ : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      R.inertia p ≤ ρ.ker ∧ (∀ q, a q = (ρ (R.frob q.val)).val.trace) ∧
      (WildReciprocity.Scalar R r.v ρ → ∃ y ∈ W, y ≠ 0 ∧
        ∀ d ∈ principalUnits D, r.localNorm N d = 1 → localAction Γ K₂ div.normalizes d y = y)

variable {cv div} {q : ℕ} [IsUltrametricDist D]

theorem DepthAtDivision.projective {u : WildReciprocity R r.v}
    (h : DepthAtDivision N R Γ p r cv div u) :
    ProjectiveConstituents N R Γ p r cv div := by
  intro a W sub ne stable irr
  obtain ⟨ρ,ct,unr,tr,test⟩ := h a W sub ne stable irr
  refine ⟨ρ,ct,unr,tr,fun sc => ?_⟩
  obtain ⟨χ,_,_,depth⟩ := test sc
  exact (norm_twist_iff stable ne irr ν).mp ⟨χ,depth⟩

/-- The implication on scalar wild inertia gives the required subspace
for every choice of the auxiliary homomorphism. -/
theorem ProjectiveConstituents.attached
    (h : ProjectiveConstituents N R Γ p r cv div)
    (prime : q.Prime) (odd : Odd q) (over : (q : 𝓞 F) ∈ r.v.asIdeal)
    (recip : R.wild r.v →* (r.v.adicCompletion F)ˣ)
    (a : N.primes V p r.v → K₂) (W : Submodule K₂ (C))
    (sub : W ≤ cuspSpace N Γ cv a) (ne : W ≠ ⊥) (stable : Stable ω W)
    (irr : ∀ Z ≤ W, Stable ω Z → Z ≠ ⊥ → Z = W) (f : C) (hf : f ∈ W) :
    Attached N R p r ν S cv recip f := by
  obtain ⟨ρ,ct,unr,trace,test⟩ := h a W sub ne stable irr
  refine ⟨ρ,ct,unr,fun q => ?_,?_⟩
  · rw [← trace]
    exact (sub hf).2 q
  apply matching_of_scalar
  intro ht
  have lc := R.smooth_at_odd prime odd over ρ ct
  have : CompactSpace (R.wild r.v) := isCompact_iff_compactSpace.mp (R.closed r.v).isCompact
  have sc : WildReciprocity.Scalar R r.v ρ := Wild.scalar_of_trace
    (ρ.comp (R.wild r.v).subtype) lc.range_finite.to_subtype ht
  obtain ⟨χ,depth⟩ := (norm_twist_iff stable ne irr ν).mpr (test sc)
  obtain ⟨y,hy,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine Submodule.subset_span ⟨W.map P,⟨f,hf,rfl⟩,stable_pull _ stable,simple_pull _ irr,
    P y,⟨y,hy,rfl⟩,fun z => nz (pullClass_injective (z.trans (map_zero P).symm)),
    class_smooth V.isOpen y,χ,?_⟩
  intro d hd
  rw [← action_pull div.normalizes,← map_smul]
  exact congrArg P (depth.fixed stable irr hy hd)

end
end ACSP.LocalGroups
