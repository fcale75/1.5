import ACSP.CompactMultiplicity

/-! # Testing two functionals on vectors with the same compact character -/
namespace ACSP.Gelfand
open Frequency Picard Weil ClassSet
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : G →* Y ≃ₗ[ℂ] Y} {U : Subgroup G} {θ : U →* ℂˣ}

theorem finite_eigenspace (adm : Admissible τ) (cp : IsCompact (U : Set G))
    (op : IsOpen (U : Set G)) (lc : IsLocallyConstant θ) :
    FiniteDimensional ℂ (eigenspace (τ.comp U.subtype) θ) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp cp
  let V : OpenSubgroup G :=
    ⟨θ.ker.map U.subtype,op.isOpenMap_subtype_val _ (lc.isOpen_fiber 1)⟩
  have cpV : IsCompact (V : Set G) :=
    (lc.isClosed_fiber 1).isCompact.image (continuous_subtype_val (p := fun g => g ∈ U))
  have : FiniteDimensional ℂ (fixedSpace τ V.toSubgroup) := adm V cpV
  have le : eigenspace (τ.comp U.subtype) θ ≤ fixedSpace τ V.toSubgroup := by
    intro x hx g hg
    obtain ⟨u,hu,rfl⟩ := hg
    exact (hx u).trans (by rw [show θ u = 1 from hu,Units.val_one,one_smul])
  exact FiniteDimensional.of_injective (Submodule.inclusion le)
    (fun a b e => Subtype.ext (congrArg (fun z : fixedSpace τ V.toSubgroup => z.val) e))

def testVector (τ : G →* Y ≃ₗ[ℂ] Y) (θ : U →* ℂˣ) (L : Y →ₗ[ℂ] ℂ) (x : Y) : Prop :=
  ∀ g : U, L (τ g.val x) = (θ g : ℂ) * L x

omit [TopologicalSpace G] in
theorem testVector.project {L : Y →ₗ[ℂ] ℂ} {x : Y} (h : testVector τ θ L x)
    (P : Projection (τ.comp U.subtype) θ) : L (P.op x) = L x := by
  have z := P.preserve x L.ker (fun g => by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero,twist,map_smul,smul_eq_mul]
    rw [show L ((τ.comp U.subtype) g x) = (θ g : ℂ) * L x from h g,
      ← mul_assoc,Units.inv_mul,one_mul])
  rwa [LinearMap.mem_ker,map_sub,sub_eq_zero] at z

variable [IsTopologicalGroup G] [TotallyDisconnectedSpace G]

theorem determinant (sm : Smooth τ) (adm : Admissible τ)
    (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (cp : IsCompact (U : Set G)) (op : IsOpen (U : Set G)) (lc : IsLocallyConstant θ)
    (R : Reversal U.subtype θ)
    {L T : Y →ₗ[ℂ] ℂ} {x y : Y}
    (a : testVector τ θ L x) (b : testVector τ θ L y)
    (c : testVector τ θ T x) (d : testVector τ θ T y) :
    L x * T y = T x * L y := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp cp
  have := finite_eigenspace adm cp op lc
  have smooth (z : Y) : IsLocallyConstant (fun u : U => (τ.comp U.subtype) u z) :=
    (sm z).comp_continuous continuous_subtype_val
  obtain ⟨P⟩ := projection_exists smooth lc
  rw [← a.project P,← b.project P,← c.project P,← d.project P]
  by_cases nx : P.op x = 0
  · simp [nx]
  obtain ⟨r,e⟩ := P.unique ir smooth lc R _ _ nx (P.eig x) (P.eig y)
  rw [← e,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

end
end ACSP.Gelfand
