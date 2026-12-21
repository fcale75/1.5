import ACSP.EvaluationFactor

/-!
# The common ball survives modulo invariant characters

At the auxiliary place the geometric input is one evaluation in the
middle of the coherent sequence. A square root at the odd level needs
only to fix the vector being evaluated. Use its full stabilizer as
the level and then restrict the resulting character to the tower.
-/
namespace ACSP.Inversion.Action.Factor
open Arithmetic Kernel Filter Topology OddTower
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R G H k M Z Y : Type} [Group R] [Group G] [Group H] [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup Z] [Module k Z]
    [AddCommGroup Y] [Module k Y] {D : Evaluation k M Z} {A : Action D R}
    [TopologicalSpace G] [TopologicalSpace H] {ρ : R →* G} {U : OpenSubgroup G}
    {L : Subgroup G} {ι : H →* G} {ω : H →* Y ≃ₗ[k] Y} {F : Y →ₗ[k] Z}
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group.FG (lattice ρ U)] [CharP k 2] [Group.IsPerfect H]
    {P X : Type} [Field P] [AddCommGroup X] [Module P X] [TopologicalSpace X]
    [NeBot (𝓝[≠] (0 : X))]

theorem survives (B : A.Factor ρ U ι ω F)
    (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (le : L ≤ U.toSubgroup) (ker : L ≤ B.π.ker)
    (W : Weil.Model P X ω) {φ : Y} (one : W.val φ 0 = 1)
    (y : Y) (r : A.Δ) {c : k} (nz : c ≠ 0)
    (value : D.Value (A.middle r).toLinearMap (F (W.difference y)) c)
    (s : U.toSubgroup) (fix : ω (B.π s.val) (W.difference y) = W.difference y)
    (sq : ρ r.val * (s.val^2)⁻¹ ∈ L) :
    ∃ f : V (L.comap (p ρ U)) k, A.Realizes ρ U (F φ) f ∧
      project (k := k) (p ρ U) L f ≠ 0 := by
  obtain ⟨T,compat,real⟩ := (B.transport le ker).theta cp
  let b := W.difference y
  let S := B.stabilizer b
  obtain ⟨χ,hχ⟩ := (B.level b).exists_character cp
  have sub : L ≤ S := B.contains le ker b
  let a : S := ⟨s.val,s.property,fix⟩
  have hr : ρ r.val ∈ S := by
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using
      S.mul_mem (sub sq) (S.pow_mem (show s.val ∈ S from a.property) 2)
  let u : S.comap (p ρ U) := ⟨j ρ U r.val,hr⟩
  have val : χ.val u = c := (hχ.value r.val hr).trans (A.computes value)
  exact ⟨T φ,real φ,OddTower.auxiliary W (properties ρ U cp dense).1 compat one y sub χ
    ((hχ.deeper sub).unique (real b)) u (val ▸ nz) a sq⟩

end
end ACSP.Inversion.Action.Factor
