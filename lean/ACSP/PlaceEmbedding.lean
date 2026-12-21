import ACSP.PlaceTower
import ACSP.OddAction

/-!
# Embedding into the cohomology of a single-place tower

The action on the direct limit is transported from conjugation
on the inverse image of the fixed factors. The evaluation of the
common ball is required only on the subgroup supported at two.
-/
namespace ACSP.Arithmetic
open Topology Filter Kernel OddTower
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {R G K H k : Type} [Group R] [Group G] [Group K] [Group H] [Field k]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {ρ : R →* G} {U : OpenSubgroup G} {cp : IsCompact (U : Set G)}
    {w : U.toSubgroup →* K} {ι : H →* G}

def placeAction {D : Type} [AddCommGroup D] [Module k D]
    (e : D ≃ₗ[k] V ((outside U w).comap (p ρ U)) k)
    (onto : Function.Surjective (p ρ U))
    (c : ∀ h ∈ ι.range, ∀ u ∈ outside U w, Commute h u) : H →* D ≃ₗ[k] D where
  toFun g := e.trans ((act k onto c (ι.rangeRestrict g)).trans e.symm)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    simp
  map_mul' a b := by
    apply LinearEquiv.ext
    intro x
    simp

omit [TotallyDisconnectedSpace G] in
theorem place_smooth {D : Type} [AddCommGroup D] [Module k D]
    [TopologicalSpace H] [TopologicalSpace K] [T2Space K]
    (e : D ≃ₗ[k] V ((outside U w).comap (p ρ U)) k)
    (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (cont : Continuous w) (ct : Continuous ι)
    (c : ∀ h ∈ ι.range, ∀ u ∈ outside U w, Commute h u) (x : D) :
    IsLocallyConstant (fun g => placeAction e (properties ρ U cp dense).1 c g x) := by
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp cp
  have cpw : IsCompact (outside U w : Set G) :=
    (isClosed_singleton.preimage cont).isCompact.image continuous_subtype_val
  obtain ⟨onto,op,proper⟩ := properties ρ U cp dense
  have : CompactSpace ((outside U w).comap (p ρ U)) :=
    isCompact_iff_compactSpace.mp (proper.isCompact_preimage cpw)
  exact ((OddTower.smooth onto op c (e x)).comp_continuous
    (show Continuous ι.rangeRestrict from ct.subtype_mk _)).comp e.symm

variable [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CharP k 2]
    [Group.FG (lattice ρ U)] [Group.IsPerfect H] [ι.range.Normal]
    {P X Y : Type} [Field P] [AddCommGroup X] [Module P X] [TopologicalSpace X]
    [NeBot (𝓝[≠] (0 : X))] [AddCommGroup Y] [Module k Y]
    {ω : H →* Y ≃ₗ[k] Y} {T : Y →ₗ[k] V ((outside U w).comap (p ρ U)) k}
    {φ : Y} {U₀ : Subgroup G} {y : V (U₀.comap (p ρ U)) k}

theorem place_embedding (S : Levels.Chain K) (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (cont : Continuous w) (surj : Function.Surjective w)
    (h : Compatible ι ω T) (M : Weil.Model P X ω)
    (criterion : Centrality (p ρ U).ker (p ρ U) ι.range)
    (one : M.val φ 0 = 1) (even : ω M.J φ = φ) (le : U₀ ≤ outside U w)
    (ball : deeper (p ρ U) k le (T φ) = y)
    (survival : project (k := k) (p ρ U) U₀ y ≠ 0) :
    let e := place_tower ρ U cp w k S dense cont surj
    let a := placeAction e (properties ρ U cp dense).1 h.commute
    (∃ F : Y →ₗ[k] PlaceHOne ρ U cp w k S, Function.Injective F ∧
      (∀ g z, F (ω g z) = a g (F z)) ∧
      Function.Injective ((project (p ρ U) (outside U w)).comp (e.toLinearMap.comp F))) ∧
      Infinite (Ab (congruence ρ U cp).ker) ∧ Infinite (congruence ρ U cp).ker := by
  intro e a
  have onto := (properties ρ U cp dense).1
  obtain ⟨inj,_,injT,big,large⟩ := OddTower.inject M onto h criterion one even le ball survival
  let b := kernelEquiv ρ U cp
  refine ⟨⟨e.symm.toLinearMap.comp T,e.symm.injective.comp injT,?_,?_⟩,
    Infinite.of_injective (abEquiv b).symm (abEquiv b).symm.injective,
    Infinite.of_injective b.symm b.symm.injective⟩
  · intro g z
    change e.symm (T (ω g z)) = e.symm (act k onto h.commute (ι.rangeRestrict g)
      (e (e.symm (T z))))
    rw [e.apply_symm_apply,h.equiv_act onto]
  · intro x z eq
    apply inj
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] using eq

end
end ACSP.Arithmetic
