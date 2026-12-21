import ACSP.FromCoherent
import ACSP.OppositePoints

/-!
# Choosing the common coherent class

The auxiliary data are at one fixed place above five. The map to
the limit under odd isogenies must respect the evaluation sequence.
The opposite translates are compared in the quotient alone.
-/
namespace ACSP.Arithmetic
open Inversion Filter Topology
noncomputable section

variable {R G k N Z : Type} [Group R] [Group G] [Field k] [CharP k 2]
    [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {ρ : R →* G} {U : OpenSubgroup G} {U₀ : Subgroup G}
    [Group.FG (lattice ρ U)] {D : Evaluation k N Z} {A : Inversion.Action D R}
    {M B M' B' Y : Type} [AddCommGroup M] [Module k M] [AddCommGroup B] [Module k B]
    [AddCommGroup M'] [Module k M'] [AddCommGroup B'] [Module k B'] [AddCommGroup Y] [Module k Y]
    {E : Evaluation k M B} {E' : Evaluation k M' B'} {r₀ : M →ₗ[k] M} {t : M' →ₗ[k] M'}
    {V : Inversion.Cover k}
    {P X H Ω : Type} [Field P] [AddCommGroup X] [Module P X] [TopologicalSpace X]
    [NeBot (𝓝[≠] (0 : X))] [Group H] [Group.IsPerfect H] [TopologicalSpace H]
    [AddCommGroup Ω] [Module k Ω] {ι : H →* G} {ω : H →* Ω ≃ₗ[k] Ω} {φ : Ω}

set_option maxHeartbeats 900000 in
theorem from_inversion (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (le : U₀ ≤ U.toSubgroup) (L : V.Square)
    (r : A.Δ) (i : Pull E D r₀ (A.middle r).toLinearMap)
    (tr : ∀ z, L.seq.Value V.onIdeal z 1 → Translates E r₀ E' t Y L z)
    (W : Weil.Model P X ω) (one : W.val φ 0 = 1) (μ : Ω)
    (F : V.H → Y → Ω →ₗ[k] Z)
    (factor : ∀ z, L.seq.Value V.onIdeal z 1 → ∀ y, A.Factor ρ U ι ω (F z y))
    (ker : ∀ z v y, U₀ ≤ (factor z v y).π.ker)
    (image : ∀ z v y, F z y (W.difference μ) =
      i.classes ((tr z v).plus y + (tr z v).minus y))
    (s : U.toSubgroup)
    (fix : ∀ z v y, ω ((factor z v y).π s.val) (W.difference μ) = W.difference μ)
    (sq : ρ r.val * (s.val^2)⁻¹ ∈ U₀) :
    ∃ z y, L.seq.Value V.onIdeal z 1 ∧ Detected A ρ U U₀ (F z y φ) := by
  obtain ⟨z,v,y,a,_,_,nz,value⟩ := Translates.choose L tr
  refine ⟨z,y,v,(factor z v y).survives cp dense le (ker z v y) W one μ r nz ?_ s
    (fix z v y) sq⟩
  rw [image z v y]
  exact value.pullback i.middle i.classes i.base i.comm i.over

end
end ACSP.Arithmetic
