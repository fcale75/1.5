import ACSP.Completion

/-!
# Recognizing the profinite completion

For each finite quotient of the dense subgroup, it suffices to
exhibit an open neighborhood of one pulling back into its kernel.
The neighborhoods need not themselves be normal subgroups.
-/
namespace ACSP.Levels
open CategoryTheory ProfiniteGrp.ProfiniteCompletion Topology Set
noncomputable section

variable {Γ A : Type} [Group Γ] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [TotallyDisconnectedSpace A] (d : Γ →* A)

def hatMap : Hat Γ →* A :=
  (lift (P := ProfiniteGrp.of A) (GrpCat.ofHom d)).hom.toMonoidHom

theorem hatMap_continuous : Continuous (hatMap d) :=
  (lift (P := ProfiniteGrp.of A) (GrpCat.ofHom d)).hom.continuous_toFun

theorem hatMap_apply (x : Γ) : hatMap d (inclusion Γ x) = d x :=
  congrArg (fun f : (GrpCat.of Γ) ⟶ (GrpCat.of A) => f.hom x)
    (lift_eta (P := ProfiniteGrp.of A) (GrpCat.ofHom d))

variable [T2Space A]

theorem hatMap_onto (dense : DenseRange d) : Function.Surjective (hatMap d) := by
  intro a
  apply (isCompact_range (hatMap_continuous d)).isClosed.closure_subset
  apply closure_mono _ (dense a)
  rintro _ ⟨x,rfl⟩
  exact ⟨_,hatMap_apply d x⟩

def detects (d : Γ →* A) : Prop :=
  ∀ N : FiniteIndexNormalSubgroup Γ, ∃ V : Set A, IsOpen V ∧ 1 ∈ V ∧
    ∀ x : Γ, d x ∈ V → x ∈ N.toSubgroup

set_option backward.isDefEq.respectTransparency false in
omit [T2Space A] in
theorem hatMap_injective (test : detects d) : Function.Injective (hatMap d) := by
  apply (injective_iff_map_eq_one _).mpr
  intro y hy
  apply Subtype.ext
  funext N
  obtain ⟨V,op,one,sub⟩ := test N
  let T := (diagram (GrpCat.of Γ)).obj N
  have dT : DiscreteTopology T := ⟨rfl⟩
  have c : Continuous (fun z : Hat Γ => (z.val N : T)) :=
    (continuous_apply N).comp continuous_subtype_val
  have o := (op.preimage (hatMap_continuous d)).inter
    ((isOpen_discrete ({y.val N} : Set T)).preimage c)
  obtain ⟨x,hx,e⟩ := (inclusion_dense Γ).exists_mem_open o
    ⟨y,by change hatMap d y ∈ V; rwa [hy],rfl⟩
  change hatMap d (inclusion Γ x) ∈ V at hx
  rw [hatMap_apply] at hx
  change (QuotientGroup.mk x : Γ ⧸ N.toSubgroup) = y.val N at e
  exact e.symm.trans ((QuotientGroup.eq_one_iff x).mpr (sub x hx))

def completionEquiv (dense : DenseRange d) (test : detects d) : Hat Γ ≃ₜ* A :=
  let e := MulEquiv.ofBijective (hatMap d) ⟨hatMap_injective d test,hatMap_onto d dense⟩
  have c : Continuous e.toEquiv := hatMap_continuous d
  ⟨e,c,c.homeoOfEquivCompactToT2.continuous_invFun⟩

end
end ACSP.Levels
