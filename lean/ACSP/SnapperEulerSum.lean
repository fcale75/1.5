import ACSP.SnapperCycles
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

variable (C : Row X) {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (d : ℕ)

/-- The alternating sum with the last term positive. The terms start at one. -/
def Row.total : ℕ → ℤ
  | 0 => 0
  | n+1 => coherentEuler p d (C.M (n+1)) - Row.total n

def Row.finite (r : ℕ) : Prop :=
  (∀ i, bounded p d (C.M i)) ∧ ∀ i, r < i → IsZero (C.M i)

theorem Row.cycles_bounded {r : ℕ} (b : C.finite p d r) (h : C.locallyExact)
    (i : ℕ) : bounded p d (kernel (C.d i)) := by
  suffices ∀ n : ℕ, r ≤ i+n → bounded p d (kernel (C.d i)) from this r (by omega)
  intro n
  induction n generalizing i with
  | zero =>
    intro hi
    apply bounded_zero
    rw [IsZero.iff_id_eq_zero,← cancel_mono (kernel.ι (C.d i))]
    exact (b.2 _ (by omega : r < i+1)).eq_of_tgt _ _
  | succ n ih =>
    intro hi
    exact (C.step p d h i (ih (i+1) (by omega)) (b.1 _)).1

theorem Row.total_eq {r : ℕ} (b : C.finite p d r) (h : C.locallyExact) (i : ℕ) :
    C.total p d (i+1) = coherentEuler p d (kernel (C.d i)) := by
  induction i with
  | zero =>
    have eq := C.zero.eq_of_tgt (C.d 0) 0
    rw [Row.total,Row.total,sub_zero,eq]
    exact (coherentEuler_iso p d (asIso (kernel.ι (0 : C.M 1 ⟶ C.M 0)))).symm
  | succ i ih =>
    rw [Row.total,ih,(C.step p d h i (C.cycles_bounded p d b h _) (b.1 _)).2,add_sub_cancel_right]

theorem Row.vanishes {r : ℕ} (b : C.finite p d r) (h : C.locallyExact) :
    C.total p d r = 0 := by
  have eq := C.total_eq p d b h r
  have z := b.2 (r+1) (by omega)
  have zk : IsZero (kernel (C.d r)) := by
    rw [IsZero.iff_id_eq_zero,← cancel_mono (kernel.ι (C.d r))]
    exact z.eq_of_tgt _ _
  rw [Row.total,euler_zero z,euler_zero zk] at eq
  omega

end
end ACSP.Polarization.Snapper
