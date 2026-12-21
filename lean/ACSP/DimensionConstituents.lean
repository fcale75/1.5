import ACSP.TwoDimensionalUnits
import ACSP.OddCuspidal
import ACSP.LowSubmodule

/-! # A dimension bound suffices at the odd division place -/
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


def DimensionConstituents (N : Norms (F := F) L) (R : Reciprocity F) (Γ : Subgroup L.H)
    (p : Pl) (r : L.Place Dˣ) {V : OpenSubgroup L.H} [Fintype (Classes Γ V.toSubgroup)]
    (cv : IsCompact (V : Set L.H)) (div : DivisionLevel r.factor V.toSubgroup) : Prop :=
  ∀ (a : N.primes V p r.v → K₂) (W : Submodule K₂ (Classes Γ V.toSubgroup → K₂)),
    W ≤ cuspSpace N Γ cv a → W ≠ ⊥ →
    Stable (localAction Γ K₂ div.normalizes) W →
    (∀ Z ≤ W, Stable (localAction Γ K₂ div.normalizes) Z → Z ≠ ⊥ → Z = W) →
    ∃ ρ : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      R.inertia p ≤ ρ.ker ∧ (∀ q, a q = (ρ (R.frob q.val)).val.trace) ∧
      (WildReciprocity.Scalar R r.v ρ → Module.finrank K₂ W ≤ 2)

variable {cv div}

omit [Fintype (Classes Γ V.toSubgroup)] [NumberField F] in
theorem open_class_kernel {W : Submodule K₂ (C)} (st : Stable ω W) :
    IsOpen ((Shear.restrict ω W st).ker : Set Dˣ) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [(V.isOpen.preimage r.inc).mem_nhds
    (show (1:Dˣ) ∈ r.factor.incl ⁻¹' (V : Set L.H) by rw [Set.mem_preimage,map_one]; exact V.one_mem)]
    with g hg
  apply MonoidHom.mem_ker.mpr
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  funext c
  change x.val (DoubleCoset.mk Γ V.toSubgroup (c.out * r.factor.incl g)) = x.val c
  apply congrArg x.val
  refine Eq.trans ?_ (out_eq' c)
  symm
  apply DoubleCoset.eq.mpr
  exact ⟨1,Γ.one_mem,r.factor.incl g,hg,by simp⟩

variable [StarRing D] [NormedStarGroup D] [ProperSpace D] [IsUltrametricDist D]
    {T : Type} [Field T] [Algebra T D]

theorem DimensionConstituents.projective (B : QuaternionModel T D)
    (norm : ∀ d, r.localNorm N d = 1 → B.normUnits d = 1)
    {l : ℕ} (odd : Odd l) (small : ‖(l:D)‖ < 1)
    (h : DimensionConstituents N R Γ p r cv div) :
    ProjectiveConstituents N R Γ p r cv div := by
  intro a W sub ne st irr
  obtain ⟨ρ,ct,unr,tr,dim⟩ := h a W sub ne st irr
  refine ⟨ρ,ct,unr,tr,fun sc => ?_⟩
  obtain ⟨y,hy,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine ⟨y,hy,nz,fun d hd one => ?_⟩
  have eq := OddDivision.principal_trivial B (Shear.restrict ω W st)
    (open_class_kernel (div := div) st) (dim sc) odd small hd (norm d one)
  exact congrArg (fun t : W ≃ₗ[K₂] W => (t ⟨y,hy⟩).val) eq

end
end ACSP.LocalGroups
