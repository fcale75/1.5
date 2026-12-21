import ACSP.QuaternionPlaces

/-!
# Rational quaternions with the topology of several completions

Inversion is continuous away from zero even when some local factors
are matrix rings. Arbitrarily small nonzero ground-field scalars
are obtained by taking reduced norms of small rational quaternions.
-/
namespace ACSP.Hermitian
open Topology Filter

variable {I F D : Type*} [DivisionRing D] [TopologicalSpace D] {A : I → Type*}
    [∀ i, NormedRing (A i)] {f : D →+* ∀ i, A i}

theorem topology_ring (h : IsInducing f) : IsTopologicalRing D where
  continuous_add := h.continuous_iff.mpr (by
    simp only [Function.comp_def,map_add]
    exact (h.continuous.comp (continuous_fst (Y := D))).add (h.continuous.comp continuous_snd))
  continuous_neg := h.continuous_iff.mpr (by simp only [Function.comp_def,map_neg]; exact h.continuous.neg)
  continuous_mul := h.continuous_iff.mpr (by
    simp only [Function.comp_def,map_mul]
    exact (h.continuous.comp (continuous_fst (Y := D))).mul (h.continuous.comp continuous_snd))

omit [TopologicalSpace D] in
theorem mapped_inverse {R : Type*} [Ring R] (g : D →+* R) (x : D) :
    g x⁻¹ = Ring.inverse (g x) := by
  by_cases nx : x = 0
  · simp [nx]
  let u := Units.map g.toMonoidHom (Units.mk0 x nx)
  exact (Ring.inverse_unit u).symm

theorem topology_inv [∀ i, CompleteSpace (A i)] (h : IsInducing f) : ContinuousInv₀ D := by
  constructor
  intro x nx
  apply h.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  let g := (Pi.evalRingHom A i).comp f
  have c : Continuous g := (continuous_apply i).comp h.continuous
  have inv : ContinuousAt Ring.inverse (g x) :=
    NormedRing.inverse_continuousAt (Units.map g.toMonoidHom (Units.mk0 x nx))
  change Tendsto (fun y => g y⁻¹) (𝓝 x) (𝓝 (g x⁻¹))
  simp_rw [mapped_inverse g]
  exact inv.tendsto.comp c.continuousAt

variable [StarRing D] [∀ i, StarRing (A i)] [∀ i, ContinuousStar (A i)]

theorem topology_star (h : IsInducing f) (st : ∀ x, f (star x) = star (f x)) :
    ContinuousStar D := by
  constructor
  apply h.continuous_iff.mpr
  simpa only [Function.comp_def,st] using h.continuous.star

variable [Field F] [CharZero F] [Algebra F D] [IsTopologicalRing D] [ContinuousStar D]
    [NeBot (𝓝[≠] (0:D))] (B : QuaternionModel F D)

include B in
theorem small_ground (W : Set D) (h : W ∈ 𝓝 (0:D)) :
    ∃ a : F, a ≠ 0 ∧ algebraMap F D a ∈ W := by
  have c : Tendsto (fun x : D => x * star x) (𝓝[≠] 0) (𝓝 0) := by
    have h₀ : Continuous (fun x : D => x * star x) := continuous_id.mul continuous_star
    simpa only [zero_mul] using
      (h₀.continuousWithinAt (x := (0:D)) (s := {(0:D)}ᶜ)).tendsto
  obtain ⟨x,nx,hx⟩ := ((eventually_mem_nhdsWithin).and (c.eventually h)).exists
  obtain ⟨a,e⟩ := B.fixed (show star (x * star x) = x * star x by rw [star_mul,star_star])
  refine ⟨a,?_,e.symm ▸ hx⟩
  intro eq
  rw [eq,map_zero] at e
  exact mul_ne_zero (show x ≠ 0 from nx) (star_ne_zero.mpr nx) e.symm

end ACSP.Hermitian
