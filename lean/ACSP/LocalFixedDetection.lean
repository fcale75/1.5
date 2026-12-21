import ACSP.AdmissibleFactor

/-! # Every nonzero local submodule meets the original level

The translates by the complementary factor of any nonzero local
submodule span the whole representation. Detect one such translate
by a compact-invariant functional and average the vector.
-/
namespace ACSP.ClassSet
open Filter Topology Weil Detection Picard Module
open scoped TensorProduct MonoidAlgebra
noncomputable section
variable {A G K X E : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E]
    (v : Factor G A) (π : A →* X ≃ₗ[K] X) (τ : G →* E ≃ₗ[K] E)

open Frequency
variable [CharZero K]

theorem project_local [TopologicalSpace G] [IsTopologicalGroup G] [TotallyDisconnectedSpace G]
    (σ : G →* X ≃ₗ[K] X) (smooth : Smooth σ)
    {U : Subgroup G} (cp : IsCompact (U : Set G))
    {Z : Submodule K X} (stable : Stable σ Z)
    (l : X →ₗ[K] K) (eq : ∀ g ∈ U, ∀ y, l (σ g y) = l y)
    {y : X} (hy : y ∈ Z) (nz : l y ≠ 0) :
    ∃ z ∈ Z, z ∈ fixedSpace σ U ∧ z ≠ 0 := by
  let _ := isCompact_iff_compactSpace.mp cp
  have orders (N : OpenNormalSubgroup U) : (Nat.card (U ⧸ N.toOpenSubgroup.toSubgroup) : K) ≠ 0 := by
    have : Finite (U ⧸ N.toOpenSubgroup.toSubgroup) :=
      N.toOpenSubgroup.toSubgroup.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have fin : FiniteOrbit (σ.comp U.subtype) 1 y := finite_of_smooth
    ((smooth y).comp_continuous continuous_subtype_val) (IsLocallyConstant.const _) orders
  obtain ⟨z,hz,avg⟩ := average _ _ fin
  have diff : z - y ∈ Z ⊓ l.ker := by
    apply avg
    intro g
    simp only [twist,MonoidHom.one_apply,inv_one,Units.val_one,one_smul]
    exact ⟨Z.sub_mem (stable g.val y hy) hy,LinearMap.mem_ker.mpr
      (by rw [map_sub]; exact sub_eq_zero.mpr (eq g.val g.property y))⟩
  refine ⟨z,(Z.sub_mem_iff_left hy).mp diff.1,?_,?_⟩
  · intro g hg
    have e := hz ⟨g,hg⟩
    rw [MonoidHom.one_apply,Units.val_one,one_smul] at e
    exact e
  intro zero
  have h := LinearMap.mem_ker.mp diff.2
  rw [zero,map_sub,map_zero,zero_sub,neg_eq_zero] at h
  exact nz h

variable [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace G]
    [IsTopologicalGroup G] [TotallyDisconnectedSpace G]
    (inc : Continuous v.incl) (sm : Smooth π)
    (irr : ∀ W, Stable π W → W ≠ ⊥ → W = ⊤)
    {U : OpenSubgroup G} (cp : IsCompact (U : Set G))
    {x : X} (hx : x ∈ fixedSpace (π.comp v.incl) U.toSubgroup) (nx : x ≠ 0)

omit [IsTopologicalGroup A] in
include inc sm irr cp hx nx in
theorem local_fixed_detection (Z : Submodule K X) (stable : Stable (π.comp v.incl) Z)
    (ne : Z ≠ ⊥) : ∃ z ∈ Z, z ∈ fixedSpace (π.comp v.incl) U.toSubgroup ∧ z ≠ 0 := by
  have smooth : Smooth (π.comp v.incl) := fun y => (sm y).comp_continuous inc
  obtain ⟨l,hit,invariant⟩ := Neighbor.compact_functional cp smooth hx nx
  obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have full := irr (cyclic π y) (Generation.orbit_stable π y)
    ((Submodule.ne_bot_iff _).mpr ⟨y,(generator π y).property,ny⟩)
  obtain ⟨a,ha⟩ : ∃ a, l (π a y) ≠ 0 := by
    by_contra! no
    have sub : cyclic π y ≤ l.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact no a
    exact hit (sub (show x ∈ cyclic π y by rw [full]; trivial))
  let b := awayPart v a
  apply project_local _ smooth cp stable (l.comp (π b.val).toLinearMap) _
    (stable (v.proj a) y hy)
  · change l (π b.val (π (v.incl (v.proj a)) y)) ≠ 0
    rw [← LinearEquiv.mul_apply,← map_mul,awayPart_mul]
    exact ha
  intro g hg z
  change l (π b.val (π (v.incl g) z)) = l (π b.val z)
  rw [← LinearEquiv.mul_apply,← map_mul,← (v.apart g b.val b.property).eq,map_mul,
    LinearEquiv.mul_apply]
  exact invariant g hg _

end
end ACSP.ClassSet
