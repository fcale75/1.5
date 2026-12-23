import ACSP.SnapperCone
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

variable {A B : Row X} (u : RowMap A B) {U : X.Opens}

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {d r : ℕ}
    (a : A.finite p d r) (b : B.finite p d r)

include a b in
theorem RowMap.cone_finite : u.cone.finite p d (r+1) := by
  constructor
  · rintro (_|i)
    · exact bounded_zero u.cone.zero
    exact (b.1 (i+1)).sum (a.1 i)
  rintro (_|i) hi
  · exact u.cone.zero
  exact (biprod_isZero_iff _ _).mpr ⟨b.2 (i+1) (by omega),a.2 i (by omega)⟩

include a b in
theorem RowMap.total_at (n : ℕ) :
    u.cone.total p d (n+1) = B.total p d (n+1) + A.total p d n := by
  have eq (i : ℕ) : coherentEuler p d (u.cone.M (i+1)) =
      coherentEuler p d (B.M (i+1)) + coherentEuler p d (A.M i) :=
    sum_euler (b.1 (i+1)) (a.1 i)
  induction n with
  | zero =>
    simp only [Row.total,eq,euler_zero A.zero,add_zero,sub_zero]
  | succ n ih =>
    rw [Row.total,eq,ih,Row.total.eq_2 B p d (n+1),Row.total.eq_2 A p d n]
    ring

include a b in
theorem RowMap.total_cone :
    u.cone.total p d (r+1) = A.total p d r - B.total p d r := by
  rw [u.total_at a b,Row.total.eq_2 B p d r,euler_zero (b.2 _ (by omega))]
  ring

end
end ACSP.Polarization.Snapper
