import ACSP.DihedralSummandSign

/-! # Placing a long root in the closure by strong approximation

The adelic map from the smaller isometry group need not be surjective
onto the stabilizer. It suffices that its rational image fixes the given
subspace and that it contains the local plane.
-/
namespace ACSP.Arithmetic.Dihedral
open Kernel Detection Topology
noncomputable section
variable {R G T A : Type} [Group R] [Group G] [Group T] [Group A]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A] [IsTopologicalGroup A]
    {ρ : R →* G} {σ : T →* A} {η : G →* A} {S J : Subgroup R}

omit [IsTopologicalGroup A] in
theorem PlaneIn.mono (h : PlaneIn ρ σ η S) (le : S ≤ J) : PlaneIn ρ σ η J := by
  obtain ⟨L,P,gl,gp,tl,tp,perf,v,i,a,ci,inc,pr,ca,away,moore,sub,eq⟩ := h
  refine ⟨L,P,gl,gp,tl,tp,perf,v,i,a,ci,inc,pr,ca,away,moore,fun x => ?_,eq⟩
  exact closure_mono (show (S.map ρ : Set G) ⊆ J.map ρ from Subgroup.map_mono le) (sub x)

variable {R' G' L P : Type} [Group R'] [Group G'] [Group L] [Group P]
    [TopologicalSpace G'] [TopologicalSpace L] [TopologicalSpace P]
    {ρ' : R' →* G'} {ι : R' →* R} {g : G' →* G}

omit [IsTopologicalGroup A] in
theorem PlaneIn.of_subgroup [Group.IsPerfect L]
    (full : DenseRange ρ') (cg : Continuous g) (eq : ∀ x, g (ρ' x) = ρ (ι x))
    (fix : ∀ x, ι x ∈ S)
    (v : Detection.Factor L A) (inc : Continuous v.incl) (pr : Continuous v.proj)
    (away : letI := v.normal
            Subsingleton (MeasurableMeta ((QuotientGroup.mk' v.incl.range).comp σ)))
    (i : P →* L) (ci : Continuous i) (moore : Function.Injective (planeRestriction i ci))
    (u : P →* G') (cu : Continuous u) (square : ∀ x, η (g (u x)) = v.incl (i x)) :
    PlaneIn ρ σ η S := by
  refine ⟨L,P,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    v,i,g.comp u,ci,inc,pr,cg.comp cu,away,moore,fun x => ?_,square⟩
  have sub : Set.range ρ' ⊆ g ⁻¹' closure (S.map ρ : Set G) := by
    rintro _ ⟨y,rfl⟩
    exact subset_closure ⟨ι y,fix y,(eq y).symm⟩
  exact closure_minimal sub (isClosed_closure.preimage cg) (full (u x))

end
end ACSP.Arithmetic.Dihedral
