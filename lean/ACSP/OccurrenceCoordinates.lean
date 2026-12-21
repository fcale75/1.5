import ACSP.TowerCoordinates

/-! # Transporting the full Weil embedding and its noncongruence property -/
namespace ACSP.Arithmetic
open Kernel OddTower Sp Sp.Parameter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R D G K k : Type} [Group R] [Group D] [Group G] [Group K] [Field k]
    [TopologicalSpace G] {ρ : R →* G} {U : OpenSubgroup G}
    (α : D ≃* R)

theorem change_lattice_fg [Group.FG (lattice ρ U)] :
    Group.FG (lattice (ρ.comp α.toMonoidHom) U) := by
  let f : lattice ρ U →* lattice (ρ.comp α.toMonoidHom) U :=
    { toFun x := ⟨α.symm x.val,by
        change ρ (α (α.symm x.val)) ∈ U
        rw [MulEquiv.apply_symm_apply]
        exact x.property⟩
      map_one' := Subtype.ext (map_one α.symm)
      map_mul' x y := Subtype.ext (map_mul α.symm _ _) }
  apply Group.fg_of_surjective (f := f)
  intro y
  exact ⟨⟨α y.val,y.property⟩,Subtype.ext (α.symm_apply_apply _)⟩

variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {w : U.toSubgroup →* K} [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [CharP k 2] {P I : Type} [NontriviallyNormedField P]
    [Fintype I] [DecidableEq I] {ι : GroupSp I P →* G}
    {S : Levels.Chain K} {cp : IsCompact (U : Set G)} {dense : DenseRange ρ}
    {cont : Continuous w} {surj : Function.Surjective w}
    {c : ∀ h ∈ ι.range, ∀ u ∈ outside U w, Commute h u}

set_option maxHeartbeats 1000000 in
theorem Occurs.coordinates [Group.FG (lattice ρ U)]
    (h : Occurs (ι := ι) S cp dense cont surj c k) :
    let _ := change_lattice_fg (ρ := ρ) (U := U) α
    Occurs (ι := ι) S cp (change_dense ρ α dense) cont surj c k := by
  intro inst
  let δ := ρ.comp α.toMonoidHom
  let dense' : DenseRange δ := change_dense ρ α dense
  let o := (properties ρ U cp dense).1
  let o' := (properties δ U cp dense').1
  let a := place_tower ρ U cp w k S dense cont surj
  let b := place_tower δ U cp w k S dense' cont surj
  obtain ⟨e,he⟩ := change_completion ρ U cp α
  let t := pull k (TowerCoordinates.over e he (outside U w))
  let T := (a.trans t).trans b.symm
  obtain ⟨⟨f,inj,proj,eq⟩,big,inf⟩ := h
  let j := (change_kernel ρ U cp α).some
  refine ⟨⟨T.toLinearMap.comp f,T.injective.comp inj,?_,?_⟩,
    Infinite.of_injective (abEquiv j).symm (abEquiv j).symm.injective,
    Infinite.of_injective j.symm j.symm.injective⟩
  · intro x y same
    apply proj
    change project (k := k) (p δ U) (outside U w) (b (b.symm (t (a (f x))))) =
      project (k := k) (p δ U) (outside U w) (b (b.symm (t (a (f y))))) at same
    rw [b.apply_symm_apply,b.apply_symm_apply,← sub_eq_zero,← map_sub,← map_sub] at same
    change project (k := k) (p ρ U) (outside U w) (a (f x)) =
      project (k := k) (p ρ U) (outside U w) (a (f y))
    rw [← sub_eq_zero,← map_sub]
    exact TowerCoordinates.detects e he _ same
  intro B _ _ σ χ smooth nt ω cov
  obtain ⟨l,hl⟩ := eq σ χ smooth nt ω cov
  refine ⟨l,fun g z => ?_⟩
  let u := ι.rangeRestrict (change l g)
  change b.symm (t (a (f (ω g z)))) =
    b.symm (OddTower.act k o' c u (b (b.symm (t (a (f z))))))
  have step : f (ω g z) = a.symm (OddTower.act k o c u (a (f z))) := hl g z
  rw [step,a.apply_symm_apply,b.apply_symm_apply]
  exact congrArg b.symm (TowerCoordinates.action e he o o' c u _)

end
end ACSP.Arithmetic
