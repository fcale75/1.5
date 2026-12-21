import ACSP.AdmissibleEvaluation

/-! # Separating an infinite dimensional local representation

An intertwiner out of an irreducible representation is determined by
its value on any nonzero vector. This controls both smoothness and
admissibility of the action of the complementary group.
-/
namespace ACSP.ClassSet
open Filter Topology Weil Detection Picard Module
open scoped TensorProduct MonoidAlgebra
noncomputable section
variable {A G K X E : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E]
    (v : Factor G A) (π : A →* X ≃ₗ[K] X) (τ : G →* E ≃ₗ[K] E)

theorem evaluation_injective (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    {x : E} (nx : x ≠ 0) {f h : localMaps v π τ} (eq : f.val x = h.val x) : f = h := by
  let W := (f.val - h.val).ker
  have stable : Stable τ W := by
    intro g y hy
    change f.val (τ g y) - h.val (τ g y) = 0
    rw [f.property,h.property,← map_sub,show f.val y - h.val y = 0 from hy,map_zero]
  have full := irr W stable ((Submodule.ne_bot_iff W).mpr ⟨x,sub_eq_zero.mpr eq,nx⟩)
  exact Subtype.ext (LinearMap.ext fun y => sub_eq_zero.mp
    (show f.val y - h.val y = 0 from (show y ∈ W by rw [full]; trivial)))

theorem away_smooth_at_vector [TopologicalSpace A] [Nontrivial E]
    (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) (sm : Smooth π) :
    Smooth (awayAction v π τ) := by
  intro f
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  obtain ⟨x,nx⟩ := exists_ne (0 : E)
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    ((sm (f.val x)).comp_continuous continuous_subtype_val) a] with u hu
  exact evaluation_injective v π τ irr nx hu

theorem away_simple_of_fixed {U : Subgroup G} [FiniteDimensional K (fixedSpace τ U)]
    (witness : ∃ x ∈ fixedSpace τ U, x ≠ 0) [Nontrivial E] [IsAlgClosed K]
    (irr : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤) (cover : copies v π τ = ⊤)
    (simple : ∀ U, Stable π U → U ≠ ⊥ → U = ⊤)
    (W : Submodule K (localMaps v π τ)) (st : Stable (awayAction v π τ) W) (ne : W ≠ ⊥) :
    W = ⊤ := by
  let Z := Submodule.span K {x : X | ∃ f ∈ W, ∃ y, f.val y = x}
  have full : Z = ⊤ := by
    apply simple
    · intro a
      change Z ≤ Z.comap (π a).toLinearMap
      apply Submodule.span_le.mpr
      rintro _ ⟨f,hf,y,rfl⟩
      exact Submodule.subset_span ⟨_,st (awayPart v a) f hf,_,(local_translation v π τ a f y).symm⟩
    obtain ⟨f,hf,nf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    intro bot
    apply nf
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    have m : f.val y ∈ Z := Submodule.subset_span ⟨f,hf,y,rfl⟩
    rw [bot] at m
    exact m
  obtain ⟨x,nx⟩ := exists_ne (0 : E)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K nx
  let e := admissible_tensor v π τ irr witness cover
  let d := (localCoeff v π τ φ).comp e.symm.toLinearMap
  have eq (f : localMaps v π τ) (y : E) : d (f.val y) = φ y • f := by
    change localCoeff v π τ φ (e.symm (e (f ⊗ₜ[K] y))) = _
    rw [e.symm_apply_apply]; rfl
  have sub : Z ≤ W.comap d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,y,rfl⟩
    change d (f.val y) ∈ W
    rw [eq]
    exact W.smul_mem _ hf
  apply top_unique
  intro f _
  have h : d (f.val x) ∈ W := sub (full.symm ▸ Submodule.mem_top)
  simpa [eq,hφ] using h

theorem away_finite [Nontrivial E]
    (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) [TopologicalSpace A] [IsTopologicalGroup A]
    [LocallyCompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] [TopologicalSpace G]
    (inc : Continuous v.incl) (pr : Continuous v.proj) (sn : Smooth τ) (ad : Admissible π) :
    Admissible (awayAction v π τ) := by
  intro U _
  have ct : Continuous (awayPart v) :=
    (continuous_id.mul (inc.comp pr).inv).subtype_mk _
  have h : ∀ᶠ a in 𝓝 (1 : A), awayPart v a ∈ U :=
    (U.isOpen.preimage ct).mem_nhds (by
      have eq : awayPart v 1 = 1 := Subtype.ext (by simp [awayPart])
      rw [Set.mem_preimage,eq]; exact U.one_mem)
  obtain ⟨x,nx⟩ := exists_ne (0 : E)
  have k : ∀ᶠ a in 𝓝 (1 : A), τ (v.proj a) x = x := by
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      ((sn x).comp_continuous pr) 1] with a ha
    exact ha.trans (by simp)
  obtain ⟨V,cp,small⟩ := compact_level (h.and k)
  have := ad V cp
  let W := fixedSpace (awayAction v π τ) U.toSubgroup
  have mem (f : W) : f.val.val x ∈ fixedSpace π V.toSubgroup := by
    intro a ha
    obtain ⟨ha₁,ha₂⟩ := small ha
    rw [local_translation v π τ a f.val x,f.property _ ha₁,ha₂]
  let j : W →ₗ[K] fixedSpace π V.toSubgroup := {
    toFun f := ⟨f.val.val x,mem f⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  exact FiniteDimensional.of_injective j fun _ _ eq =>
    Subtype.ext (evaluation_injective v π τ irr nx (congrArg Subtype.val eq))

theorem tensor_factor_of_fixed {U : Subgroup G} [FiniteDimensional K (fixedSpace τ U)]
    (witness : ∃ x ∈ fixedSpace τ U, x ≠ 0) [TopologicalSpace A] [IsTopologicalGroup A]
    [LocallyCompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] [TopologicalSpace G]
    [IsAlgClosed K] [Nontrivial E] [Nontrivial X]
    (inc : Continuous v.incl) (pr : Continuous v.proj)
    (sm : Smooth π) (ad : Admissible π) (simple : ∀ U, Stable π U → U ≠ ⊥ → U = ⊤)
    (sn : Smooth τ) (irr : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤)
    (cover : copies v π τ = ⊤) : IsTensorFactor v π τ := by
  have nt : Nontrivial (localMaps v π τ) := by
    by_contra! h
    have zero : copies v π τ ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,_,eq,y,rfl⟩
      have hz : (⟨l,eq⟩ : localMaps v π τ) = 0 := Subsingleton.elim _ _
      exact DFunLike.congr_fun (congrArg Subtype.val hz) y
    rw [cover] at zero
    exact top_ne_bot (le_bot_iff.mp zero)
  exact ⟨localMaps v π τ,inferInstance,inferInstance,nt,awayAction v π τ,
    away_smooth_at_vector v π τ irr sm,away_finite v π τ irr inc pr sn ad,
    away_simple_of_fixed v π τ witness irr cover simple,
    admissible_tensor v π τ irr witness cover,local_translation v π τ⟩

end
end ACSP.ClassSet


