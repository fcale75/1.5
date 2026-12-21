import ACSP.OddCohomologySystem

/-! # The direct limit of first cohomology at odd levels -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj
open LocalFrameMap
noncomputable section

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]

set_option maxHeartbeats 800000

namespace OddCohomology
open scoped Classical

variable [CharP k 2] {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    (L : X.left.Modules) (van : ∀ j : OddIndex, affineAcyclic (bundle L j))

abbrev Limit := Module.DirectLimit (H D L) (step D L van)

def inc (j : OddIndex) : H D L j →ₗ[k] Limit D L van :=
  Module.DirectLimit.of k OddIndex (H D L) (step D L van) j

theorem inc_step {i j : OddIndex} (h : i ≤ j) (x : H D L i) :
    inc D L van j (step D L van i j h x) = inc D L van i x :=
  Module.DirectLimit.of_f

def space (j : OddIndex) : Submodule k (Limit D L van) := (inc D L van j).range

theorem cover (z : Limit D L van) : ∃ j, z ∈ space D L van j := by
  obtain ⟨j,x,h⟩ := Module.DirectLimit.exists_of z
  exact ⟨j,x,h⟩

theorem grow {i j : OddIndex} (h : i ≤ j) : space D L van i ≤ space D L van j := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,inc_step D L van h x⟩

def multiplier (a j : OddIndex) : H D L j →ₗ[k] H D L (a*j) :=
  pullFirstOver (Over.w ((𝟙 X)^a.n)) D D (van (a*j)) (bundleTransition L (times_mul a j))

theorem inc_multiplier (a j : OddIndex) (x : H D L j) :
    inc D L van (a*j) (multiplier D L van a j x) = inc D L van j x := by
  refine Eq.trans ?_ (inc_step D L van (a.divides j) x)
  unfold step multiplier
  have h (b : OddIndex) (e : times X b ≫ times X j = times X (a*j)) (eq : b = a) :
      pullFirstOver (Over.w ((𝟙 X)^b.n)) D D (van (a*j)) (bundleTransition L e) x =
        pullFirstOver (Over.w ((𝟙 X)^a.n)) D D (van (a*j))
          (bundleTransition L (times_mul a j)) x := by
    subst b
    rfl
  exact congrArg (inc D L van (a*j))
    (h _ (step_eq (a.divides j)) (ratio_unique _ a rfl)).symm

variable [IsCommMonObj X] [IsProper X.hom] [ConnectedSpace X.left] [IsAlgClosed k]
    (et : oddEtale X) (free : locallyFreeOne L)

omit [CharP k 2] [IsCommMonObj X] [IsProper X.hom] [ConnectedSpace X.left] [IsAlgClosed k] in
include free in
theorem free_bundle (j : OddIndex) : locallyFreeOne (bundle L j) := by
  intro x
  obtain ⟨U,hx,z,hz⟩ := free (times X j x)
  exact ⟨times X j ⁻¹ᵁ U,hx,_,inverseImage_frame (times X j) hz⟩

include et free in
theorem step_injective {i j : OddIndex} (h : i ≤ j) :
    Function.Injective (step D L van i j h) :=
  odd_power_injective D et (ratio h) (free_bundle L free i)
    (transitionIso L (step_eq h)) (van j)

include et free in
theorem inc_injective (j : OddIndex) : Function.Injective (inc D L van j) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨i,h,hi⟩ := Module.DirectLimit.of.zero_exact (f := step D L van) (i := j) (x := x) hx
  exact step_injective D L van et free h (hi.trans (map_zero _).symm)

def identify (et : oddEtale X) (free : locallyFreeOne L) (j : OddIndex) :
    H D L j ≃ₗ[k] space D L van j :=
  LinearEquiv.ofInjective (inc D L van j) (inc_injective D L van et free j)
instance limitGroup : AddCommGroup (Limit D L van) :=
  Module.DirectLimit.addCommGroup (H D L) (step D L van)

end OddCohomology

end
end ACSP.Inversion.ProjectivePair.Cech

