import ACSP.ThetaLift

/-! # Prime-to-characteristic roots of unity are detected at rational points

This applies to the full coordinate ring, including any nilpotents.
The geometric sum evaluates to n at every maximal ideal.
-/
namespace ACSP.Inversion
noncomputable section
variable {k R : Type} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    [FiniteDimensional k R]

theorem root_detected_on_points {n : ℕ} (unit : (n : k) ≠ 0)
    (u : Rˣ) (kill : u ^ n = 1) (values : ∀ p : R →ₐ[k] k, p u.val = 1) : u = 1 := by
  let s := ∑ i ∈ Finset.range n, u.val ^ i
  have inv : IsUnit s := by
    by_contra bad
    obtain ⟨I,hi,le⟩ := Ideal.exists_le_maximal (Ideal.span {s})
      (fun h => bad (Ideal.span_singleton_eq_top.mp h))
    obtain ⟨p,hp⟩ := maximal_of_point k I hi
    have zero := (hp s).mpr (le (Ideal.subset_span (Set.mem_singleton s)))
    apply unit
    simpa [s,map_pow,values] using zero
  have rel : s * (u.val - 1) = 0 := by
    unfold s
    rw [geom_sum_mul,← Units.val_pow_eq_pow_val,kill,Units.val_one,sub_self]
  exact Units.ext (sub_eq_zero.mp (inv.mul_right_eq_zero.mp rel))

end
end ACSP.Inversion
