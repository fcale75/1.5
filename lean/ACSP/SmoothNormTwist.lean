import ACSP.ProjectiveDivision
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Automatic smoothness of the norm twists in the class space -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain ClassSet FiniteIdeles Hecke DoubleCoset Weil
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {V : OpenSubgroup L.H}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {K : Type} [Field K]

theorem Place.localNorm_open (r : L.Place Dˣ) (N : Norms (F := F) L) :
    IsOpenMap (r.localNorm N) := by
  have cp : IsCompact (localUnits r.v : Set (r.v.adicCompletion F)ˣ) :=
    Submonoid.units_isCompact (isCompact_iff_compactSpace.mpr (local_compact r.v))
  have := cp.locallyCompactSpace_of_mem_nhds_of_group
    ((local_open r.v).mem_nhds (localUnits r.v).one_mem)
  have op := (N.n r.v).isOpenMap_of_sigmaCompact (N.surj r.v) (N.ct r.v)
  exact op.comp r.chart.toHomeomorph.isOpenMap

variable {div : DivisionLevel r.factor V.toSubgroup}
local notation "ω" => localAction Γ K div.normalizes
local notation "ν" => r.localNorm N

theorem smooth_norm_twist {χ : (r.v.adicCompletion F)ˣ →* Kˣ}
    {f : Classes Γ V.toSubgroup → K} (nz : f ≠ 0)
    (fix : ∀ d ∈ principalUnits D, (χ (ν d)).val • ω d f = f) :
    IsLocallyConstant χ := by
  apply smooth_of_near_one
  have openU : IsOpen (principalUnits D ∩ r.factor.incl ⁻¹' (V : Set L.H)) :=
    (isOpen_lt (Units.continuous_val.sub continuous_const).norm continuous_const).inter
      (V.isOpen.preimage r.inc)
  have near := (r.localNorm_open N) _ openU
  have one : (1 : (r.v.adicCompletion F)ˣ) ∈
      ν '' (principalUnits D ∩ r.factor.incl ⁻¹' (V : Set L.H)) :=
    ⟨1,⟨by simp [principalUnits],by simp⟩,map_one _⟩
  filter_upwards [near.mem_nhds one] with z hz
  obtain ⟨d,⟨hd,hv⟩,rfl⟩ := hz
  have trivial : ω d f = f := by
    funext c
    change f (DoubleCoset.mk Γ V.toSubgroup (c.out * r.factor.incl d)) = f c
    apply congrArg f
    conv_rhs => rw [← out_eq' c]
    exact (DoubleCoset.eq.mpr ⟨1,Γ.one_mem,r.factor.incl d,hv,by simp⟩).symm
  apply Units.ext
  apply smul_left_injective K nz
  have h := fix d hd
  rw [trivial] at h
  exact h.trans (one_smul K f).symm

/-- For a constituent of the finite class space the twisting character
can always be taken smooth. -/
theorem smooth_norm_twist_iff [IsAlgClosed K] [IsUltrametricDist D]
    {W : Submodule K (Classes Γ V.toSubgroup → K)} [FiniteDimensional K W]
    (stable : Stable ω W) (ne : W ≠ ⊥)
    (irr : ∀ Z ≤ W, Stable ω Z → Z ≠ ⊥ → Z = W) (N : Norms (F := F) L) :
    (∃ χ : (r.v.adicCompletion F)ˣ →* Kˣ, IsLocallyConstant χ ∧
      DivisionDepthZero ω W (χ.comp (r.localNorm N))) ↔
    ∃ f ∈ W, f ≠ 0 ∧ ∀ d ∈ principalUnits D, r.localNorm N d = 1 → ω d f = f := by
  have eq := norm_twist_iff stable ne irr (r.localNorm N)
  constructor
  · rintro ⟨χ,_,h⟩
    exact eq.mp ⟨χ,h⟩
  intro h
  obtain ⟨χ,depth⟩ := eq.mpr h
  obtain ⟨f,hf,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact ⟨χ,smooth_norm_twist (N := N) (div := div) nz
    (fun _ hd => depth.fixed stable irr hf hd),depth⟩

end
end ACSP.LocalGroups
