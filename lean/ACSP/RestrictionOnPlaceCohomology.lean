import ACSP.RestrictedPlaceTower

/-! # Restriction of the local representation on degree-one cohomology

The induced map need only be injective on classes distinguished by
their images on the congruence kernel modulo invariant characters. -/
namespace ACSP.Arithmetic.RestrictedPlace
open Levels Kernel OddTower
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {G R H K k : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] [Group R] [Group H] [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [Field k] [CharP k 2]
    {ρ : R →* G} {U W : OpenSubgroup G} {w : U.toSubgroup →* K}
    {ι : H →* G} [Group.FG (lattice ρ U)] [Group.FG (lattice ρ W)]
    (le : W ≤ U) (cp : IsCompact (U : Set G)) (cw : IsCompact (W : Set G))
    (dense : DenseRange ρ) (ct : Continuous w) (sur : Function.Surjective w)


theorem transfer (T : Chain K) {X : Type} [AddCommGroup X] [Module k X]
    (f : X →ₗ[k] PlaceHOne ρ U cp w k T)
    (inj : Function.Injective ((project (p ρ U) (outside U w)).comp
      ((place_tower ρ U cp w k T dense ct sur).toLinearMap.comp f)))
    (c : ∀ g ∈ ι.range, ∀ u ∈ outside U w, Commute g u) :
    let a := place_tower ρ U cp w k T dense ct sur
    let b := place_tower ρ W cw (toImage w le) k (chain w le T) dense
      (continuous w le ct) (onto w le)
    let op := placeAction (ι := ι) a (properties ρ U cp dense).1 c
    let op' := placeAction (ι := ι) b (properties ρ W cw dense).1 (commute w le c)
    ∃ l : X →ₗ[k] PlaceHOne ρ W cw (toImage w le) k (chain w le T), Function.Injective l ∧
      Function.Injective ((project (p ρ W) (outside W (toImage w le))).comp
        (b.toLinearMap.comp l)) ∧
      ∀ (g : H) (x y : X), f x = op g (f y) → l x = op' g (l y) := by
  intro a b op op'
  obtain ⟨e,_,he⟩ := change_level ρ W U cw cp dense
  let t := TowerCoordinates.shrink (k := k) e he (outside_sub w le)
  let l := b.symm.toLinearMap.comp (t.comp (a.toLinearMap.comp f))
  have eq : b.toLinearMap.comp l = t.comp (a.toLinearMap.comp f) := by
    apply LinearMap.ext
    intro x
    exact b.apply_symm_apply _
  have proj : Function.Injective ((project (p ρ W) (outside W (toImage w le))).comp
      (b.toLinearMap.comp l)) := by
    rw [eq]
    exact TowerCoordinates.shrink_injective e he (outside_sub w le) _ inj
  refine ⟨l,fun _ _ h => proj (congrArg
    (fun z => project (k := k) (p ρ W) (outside W (toImage w le)) (b z)) h),proj,?_⟩
  intro g x y h
  let u := ι.rangeRestrict g
  have aeq : f x = a.symm (act k (properties ρ U cp dense).1 c u (a (f y))) := h
  change b.symm (t (a (f x))) = b.symm (act k (properties ρ W cw dense).1
    (commute w le c) u (b (b.symm (t (a (f y))))))
  rw [aeq,a.apply_symm_apply,b.apply_symm_apply]
  exact congrArg b.symm (TowerCoordinates.shrink_action e he (outside_sub w le)
    (properties ρ U cp dense).1 (properties ρ W cw dense).1 c (commute w le c) u _)

end
end ACSP.Arithmetic.RestrictedPlace
