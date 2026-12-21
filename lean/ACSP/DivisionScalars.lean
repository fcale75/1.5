import ACSP.DivisionReduction
import ACSP.ResidueFrobenius
import ACSP.QuaternionPlaces

/-!
# Scalars in the residue field of a quaternion division algebra

The trace of a unitary element reduces to a scalar. If the element
itself also reduces to a scalar then conjugation fixes its reduction.
-/
namespace ACSP.OddDivision
open Filter Topology
noncomputable section
variable {A : Type} [NormedDivisionRing A] [IsUltrametricDist A]

open Hermitian IsLocalRing
variable {K k : Type} [NontriviallyNormedField K] [CharZero K] [Field k]
    [StarRing A] [NormedStarGroup A] [NormedAlgebra K A]
    (C : QuaternionModel K A) {O : Subring K} [IsLocalRing O]
    (mem : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1) (small : ∀ x : O, residue O x = 0 ↔ ‖x.val‖ < 1)
    (π : order A →+* k) (ker : ∀ x : order A, π x = 0 ↔ ‖x.val‖ < 1)

omit [StarRing A] [NormedStarGroup A] [CharZero K] [IsLocalRing O] in
def integralScalar (A : Type) [NormedDivisionRing A] [IsUltrametricDist A]
    [NormedAlgebra K A] : O →+* order A :=
  ((algebraMap K A).comp O.subtype).codRestrict (order A) fun x => by
    change ‖algebraMap K A x.val‖ ≤ 1
    rw [norm_algebraMap']
    exact (mem _).mp x.property

omit [StarRing A] [NormedStarGroup A] [CharZero K] in
def residueScalar : ResidueField O →+* k :=
  Ideal.Quotient.lift (maximalIdeal O) (π.comp (integralScalar mem A)) fun x hx => by
    rw [RingHom.comp_apply,ker]
    change ‖algebraMap K A x.val‖ < 1
    rw [norm_algebraMap',← small,residue_eq_zero_iff]
    exact hx

include C in
theorem trace_scalar (g : unitary A) :
    π (integralValue g) + π (integralValue g⁻¹) ∈ Set.range (residueScalar mem small π ker) := by
  obtain ⟨t,ht⟩ := C.fixed (x := g.val + star g.val) (by simp [add_comm])
  have a : t ∈ O := by
    rw [mem,← norm_algebraMap' A t,ht]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (by rw [norm_star,norm_unitary,max_self])
  refine ⟨residue O ⟨t,a⟩,?_⟩
  rw [← map_add]
  exact congrArg π (show integralScalar mem A ⟨t,a⟩ =
    integralValue g + integralValue g⁻¹ from Subtype.ext ht)

include C in
omit [CharZero K] in
theorem fixed_residue (g : unitary A)
    (h : π (integralValue g) ∈ Set.range (residueScalar mem small π ker)) :
    π (integralValue g) = π (integralValue g⁻¹) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨t,rfl⟩ := residue_surjective a
  let b := integralScalar mem A t
  change π b = π (integralValue g) at ha
  rw [← ha,← sub_eq_zero,← map_sub,ker]
  have bd := (ker (b - integralValue g)).mp (by rw [map_sub,ha,sub_self])
  change ‖algebraMap K A t.val - g.val‖ < 1 at bd
  change ‖algebraMap K A t.val - star g.val‖ < 1
  rwa [← C.star_scalar t.val,← star_sub,norm_star]

end
end ACSP.OddDivision

