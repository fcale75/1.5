import ACSP.PlaceEmbedding
import ACSP.ReduceParameter

/-!
# All Weil parameters in the same cohomology tower

Fix one initial lattice and one projection at an odd place. The map
from the space of functions into cohomology is independent of the
character. Only the identification of the local group changes.
-/
namespace ACSP.Arithmetic
open Topology Filter Kernel OddTower Sp Sp.Parameter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R G K k : Type} [Group R] [Group G] [Group K] [Field k]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {ρ : R →* G} {U : OpenSubgroup G} {w : U.toSubgroup →* K}
    [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CharP k 2]
    [Group.FG (lattice ρ U)]
    {P I : Type} [NontriviallyNormedField P] [CharZero P] [IsUltrametricDist P]
    [ProperSpace P] [Fintype I] [DecidableEq I] [NeBot (𝓝[≠] (0 : I → P))]
    {ι : GroupSp I P →* G} [ι.range.Normal]
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P}
    {T : Test k I P →ₗ[k] V ((outside U w).comap (p ρ U)) k}
    {φ : Test k I P} {U₀ : Subgroup G} {y : V (U₀.comap (p ρ U)) k}
    {ψ : Multiplicative P →* kˣ} {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}

set_option maxHeartbeats 900000 in
theorem all_parameters (S : Levels.Chain K) (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (cont : Continuous w) (surj : Function.Surjective w)
    (h : Compatible ι ω T) (M : Weil.Model P (I → P) ω)
    (criterion : Centrality (p ρ U).ker (p ρ U) ι.range)
    (eval : M.val φ = φ.val) (one : φ.val 0 = 1) (even : ω M.J φ = φ) (le : U₀ ≤ outside U w)
    (ball : deeper (p ρ U) k le (T φ) = y)
    (survival : project (k := k) (p ρ U) U₀ y ≠ 0)
    (cov : Covariant lc ω) (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    {l : ℕ} (decay : ‖(l:P)‖ < 1) (nk : (l:k) ≠ 0) :
    let e := place_tower ρ U cp w k S dense cont surj
    let a := placeAction e (properties ρ U cp dense).1 h.commute
    (∃ F : Test k I P →ₗ[k] PlaceHOne ρ U cp w k S, Function.Injective F ∧
      Function.Injective ((project (p ρ U) (outside U w)).comp (e.toLinearMap.comp F)) ∧
      ∀ {B : Type} [CommRing B] [IsDomain B] (σ : B →+* k) (χ : Multiplicative P →* Bˣ)
        (smooth : IsLocallyConstant (fun x : P => χ (.ofAdd x))),
        (∃ t, χ (.ofAdd t) ≠ 1) →
        ∀ ω' : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P,
        Covariant (reduce_lc σ smooth) ω' →
        ∃ c : Pˣ, ∀ g z, F (ω' g z) = a (change c g) (F z)) ∧
      Infinite (Ab (congruence ρ U cp).ker) ∧ Infinite (congruence ρ U cp).ker := by
  have : Group.IsPerfect (GroupSp I P) := Sp.perfect
  obtain ⟨⟨F,inj,eq,proj⟩,big,large⟩ :=
    place_embedding S cp dense cont surj h M criterion (by rw [eval,one]) even le ball survival
  refine ⟨⟨F,inj,proj,?_⟩,big,large⟩
  intro B _ _ σ χ smooth nz ω' cov'
  obtain ⟨c,rfl⟩ := all_characters cov cov' nt (reduce_ne σ decay nk smooth nz) φ one
  exact ⟨c,fun g z => eq (change c g) z⟩

end
end ACSP.Arithmetic
