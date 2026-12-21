import ACSP.LocalCyclicAdmissible

/-! # A tensor factor at every place with a prescribed fixed vector level -/
namespace ACSP.ClassSet
open Filter Topology Weil Detection Picard Module
open scoped TensorProduct MonoidAlgebra
noncomputable section
variable {A G K X E : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E]
    (v : Factor G A) (π : A →* X ≃ₗ[K] X) (τ : G →* E ≃ₗ[K] E)

variable [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace G]
    [IsTopologicalGroup G] [TotallyDisconnectedSpace G]
    (inc : Continuous v.incl) (sm : Smooth π)
    (irr : ∀ W, Stable π W → W ≠ ⊥ → W = ⊤)
    {U : OpenSubgroup G} (cp : IsCompact (U : Set G))
    {x : X} (hx : x ∈ fixedSpace (π.comp v.incl) U.toSubgroup) (nx : x ≠ 0)
variable [LocallyCompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (pr : Continuous v.proj) (ad : Admissible π)

variable [CharZero K] [IsAlgClosed K]

include inc sm pr ad irr cp hx nx in
theorem smooth_tensor_factor :
    ∃ (W : Submodule K X) (_ : Nontrivial W) (σ : G →* W ≃ₗ[K] W),
      Smooth σ ∧ Admissible σ ∧ (∀ T, Stable σ T → T ≠ ⊥ → T = ⊤) ∧
      (∃ w ∈ fixedSpace σ U.toSubgroup, w ≠ 0) ∧
      copies v π σ = ⊤ ∧ IsTensorFactor v π σ := by
  have : Nontrivial X := ⟨x,0,nx⟩
  obtain ⟨y,_,fy,ny,simple⟩ := minimal_local v π inc sm irr cp hx nx pr ad
  let W := cyclic (π.comp v.incl) y
  let z : W := generator (π.comp v.incl) y
  have nz : z ≠ 0 := fun h => ny (congrArg Subtype.val h)
  have nt : Nontrivial W := ⟨z,0,nz⟩
  let σ := Shear.restrict (π.comp v.incl) W (Generation.orbit_stable _ _)
  have eq (g : G) (w : W) : W.subtype (σ g w) = π (v.incl g) (W.subtype w) := rfl
  have sn : Smooth σ := local_smooth inc sm W.subtype W.injective_subtype eq
  have cover := local_isotypic irr W.subtype W.injective_subtype eq z ny
  have ir : ∀ T, Stable σ T → T ≠ ⊥ → T = ⊤ := restrict_simple _ simple
  have ex : ∃ w ∈ fixedSpace σ U.toSubgroup, w ≠ 0 :=
    ⟨z,fun g hg => Subtype.ext (fy g hg),nz⟩
  have finite : Admissible σ := by
    intro V _
    let Y := (W ⊓ fixedSpace (π.comp v.incl) V.toSubgroup : Submodule K X)
    have : FiniteDimensional K Y := cyclic_finite v π inc sm pr ad y V
    let i : fixedSpace σ V.toSubgroup →ₗ[K] Y := {
      toFun w := ⟨w.val.val,w.val.property,fun g hg => congrArg Subtype.val (w.property g hg)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    exact FiniteDimensional.of_injective i (fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun t : Y => t.val) h)))
  have := finite U cp
  exact ⟨W,nt,σ,sn,finite,ir,ex,cover,
    tensor_factor_of_fixed v π σ ex inc pr sm ad irr sn ir cover⟩

end
end ACSP.ClassSet
