import ACSP.MovingHeckeEigenvector
import ACSP.CyclicQuotient

/-! # An obstruction in the ordinary common kernel of the Hecke operators

A principal unit of reduced norm one which moves a vector killed
by every Hecke square also moves a generator of a simple quotient
of dimension at least three, with every Hecke operator zero. -/
namespace ACSP.OddDivision
open Module ClassSet Picard Weil
noncomputable section
variable {k V Q : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (T : Q → End k V)

variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D] [StarRing D]
    {K : Type} [Field K] [Algebra K D] (B : Hermitian.QuaternionModel K D)
    [IsAlgClosed k] [CharP k 2] (π : Dˣ →* V ≃ₗ[k] V)
    (comm : ∀ q r, Commute (T q) (T r))
    (act : ∀ q g z, T q (π g z) = π g (T q z))
    (sm : Smooth π) {p : ℕ} (odd : Odd p) (small : ‖(p:D)‖ < 1)


def smallZeroQuotients : Prop :=
  ∀ x : V, (∀ q, T q x = 0) →
    ∀ S : SimpleQuotient π x, finrank k (cyclic π x ⧸ S.N) ≤ 2

include comm act sm odd small in
theorem large_zero_quotient {x : V} (sq : ∀ q, T q (T q x) = 0)
    {d : Dˣ} (hd : d ∈ principalUnits D) (one : B.normUnits d = 1) (move : π d x ≠ x) :
    ∃ y : V, (∀ q, T q y = 0) ∧ ∃ S : SimpleQuotient π y,
      2 < finrank k (cyclic π y ⧸ S.N) ∧
      S.σ d (S.N.mkQ (generator π y)) ≠ S.N.mkQ (generator π y) := by
  obtain ⟨n,no,per⟩ := principal_period π (smooth_open_kernel sm) odd small hd
  have nn : (n:k) ≠ 0 := by rw [odd_cast_two k no]; exact one_ne_zero
  obtain ⟨y,kill,c,ne,nz,eq⟩ := moved_on_joint_kernel T π comm act sq move nn per
  obtain ⟨S⟩ := exists_simple π y nz
  have h : S.σ d (S.N.mkQ (generator π y)) ≠ S.N.mkQ (generator π y) := by
    rw [S.eigen d c eq]
    intro f
    exact ne (smul_left_injective k S.nz (f.trans (one_smul k _).symm))
  refine ⟨y,kill,S,lt_of_not_ge ?_,h⟩
  intro dim
  have killD := principal_trivial_mod_two B S.σ (smooth_open_kernel (S.smooth sm)) dim
    odd small hd one
  exact h (by rw [killD]; rfl)

include comm act sm odd small in
theorem fixed_of_small_zero_quotients (bound : smallZeroQuotients T π)
    {x : V} (sq : ∀ q, T q (T q x) = 0) :
    ∀ d ∈ principalUnits D, B.normUnits d = 1 → π d x = x := by
  intro d hd one
  by_contra move
  obtain ⟨y,kill,S,large,_⟩ := large_zero_quotient T B π comm act sm odd small sq hd one move
  exact large.not_ge (bound y kill S)

end
end ACSP.OddDivision
