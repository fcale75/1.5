import ACSP.LocalEvaluation
import ACSP.CompactLevel
import ACSP.SmoothAdelic

/-! # The action away from the chosen place on the multiplicity space -/
namespace ACSP.ClassSet
open Filter Topology
open Weil Detection Picard Module
open scoped TensorProduct MonoidAlgebra
noncomputable section
variable {A G K X E : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E]
    (v : Factor G A) (π : A →* X ≃ₗ[K] X) (τ : G →* E ≃ₗ[K] E)

def awayPart (a : A) : v.proj.ker :=
  ⟨a * (v.incl (v.proj a))⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,v.left,mul_inv_cancel]⟩

theorem awayPart_mul (a : A) : (awayPart v a).val * v.incl (v.proj a) = a :=
  inv_mul_cancel_right _ _

def awayAction : v.proj.ker →* (localMaps v π τ ≃ₗ[K] localMaps v π τ) := by
  let ρ : v.proj.ker →* ((E →ₗ[K] X) ≃ₗ[K] (E →ₗ[K] X)) := {
    toFun := fun a => (LinearEquiv.refl K E).arrowCongr (π a.val)
    map_one' := by
      change (LinearEquiv.refl K E).arrowCongr (π 1) = _
      rw [map_one]; rfl
    map_mul' := by
      intro a b
      change (LinearEquiv.refl K E).arrowCongr (π (a.val * b.val)) = _
      rw [map_mul]; rfl }
  apply Shear.restrict ρ
  intro a f hf g x
  change π a.val (f (τ g x)) = π (v.incl g) (π a.val (f x))
  rw [hf g x,← LinearEquiv.mul_apply,← map_mul,
    ← (v.apart g a.val a.property).eq,map_mul,LinearEquiv.mul_apply]

theorem local_translation (a : A) (f : localMaps v π τ) (y : E) :
    π a (f.val y) = (awayAction v π τ (awayPart v a) f).val (τ (v.proj a) y) := by
  change _ = π (awayPart v a).val (f.val (τ (v.proj a) y))
  rw [f.property,← LinearEquiv.mul_apply,← map_mul,awayPart_mul]

variable [FiniteDimensional K E]

theorem away_smooth [TopologicalSpace A] (sm : Smooth π) : Smooth (awayAction v π τ) := by
  intro f
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  let b := finBasis K E
  have h : ∀ᶠ u in 𝓝 a, ∀ i, π u.val (f.val (b i)) = π a.val (f.val (b i)) :=
    eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp
      ((sm (f.val (b i))).comp_continuous continuous_subtype_val) a
  filter_upwards [h] with u hu
  exact Subtype.ext (b.ext hu)

theorem away_simple [Nontrivial E] [IsAlgClosed K]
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
  let b := finBasis K E
  let i : Fin (finrank K E) := ⟨0,finrank_pos⟩
  let e := localTensor v π τ irr cover
  let d := (localCoeff v π τ (b.coord i)).comp e.symm.toLinearMap
  have eq (f : localMaps v π τ) (y : E) : d (f.val y) = b.coord i y • f := by
    change localCoeff v π τ (b.coord i) (e.symm (e (f ⊗ₜ[K] y))) = _
    rw [e.symm_apply_apply]; rfl
  have sub : Z ≤ W.comap d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,y,rfl⟩
    change d (f.val y) ∈ W
    rw [eq]
    exact W.smul_mem _ hf
  apply top_unique
  intro f _
  have h : d (f.val (b i)) ∈ W := sub (full.symm ▸ Submodule.mem_top)
  simpa [eq] using h

theorem away_admissible [TopologicalSpace A] [IsTopologicalGroup A]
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
  let b := finBasis K E
  have k : ∀ᶠ a in 𝓝 (1 : A), τ (v.proj a) = 1 := by
    have near : ∀ᶠ a in 𝓝 (1 : A), ∀ i, τ (v.proj a) (b i) = τ (v.proj 1) (b i) :=
      eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp
        ((sn (b i)).comp_continuous pr) 1
    filter_upwards [near] with a ha
    simpa using (show τ (v.proj a) = τ (v.proj 1) from LinearEquiv.toLinearMap_injective (b.ext ha))
  obtain ⟨V,cp,small⟩ := compact_level (h.and k)
  have := ad V cp
  let W := fixedSpace (awayAction v π τ) U.toSubgroup
  have mem (f : W) (y : E) : f.val.val y ∈ fixedSpace π V.toSubgroup := by
    intro a ha
    obtain ⟨ha₁,ha₂⟩ := small ha
    rw [local_translation v π τ a f.val y,f.property _ ha₁,ha₂]
    rfl
  let j : W →ₗ[K] (E →ₗ[K] fixedSpace π V.toSubgroup) := {
    toFun f := f.val.val.codRestrict _ (mem f)
    map_add' := by intro f g; rfl
    map_smul' := by intro c f; rfl }
  refine FiniteDimensional.of_injective j ?_
  intro f g eq
  exact Subtype.ext (Subtype.ext (LinearMap.ext fun y =>
    congrArg Subtype.val (DFunLike.congr_fun eq y)))

/-- A tensor factor, with an irreducible smooth admissible complement. -/
def IsTensorFactor [TopologicalSpace A] : Prop :=
  ∃ (Y : Type) (_ay : AddCommGroup Y) (_my : Module K Y) (_ : Nontrivial Y)
    (η : v.proj.ker →* Y ≃ₗ[K] Y), Smooth η ∧ Admissible η ∧
    (∀ W, Stable η W → W ≠ ⊥ → W = ⊤) ∧
    ∃ e : Y ⊗[K] E ≃ₗ[K] X, ∀ a : A, ∀ f : Y, ∀ x : E,
      π a (e (f ⊗ₜ[K] x)) = e (η (awayPart v a) f ⊗ₜ[K] τ (v.proj a) x)

theorem tensor_factor [TopologicalSpace A] [IsTopologicalGroup A]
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
    away_smooth v π τ sm,away_admissible v π τ inc pr sn ad,away_simple v π τ irr cover simple,
    localTensor v π τ irr cover,local_translation v π τ⟩

end
end ACSP.ClassSet

