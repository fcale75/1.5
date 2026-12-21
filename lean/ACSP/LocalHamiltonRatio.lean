import ACSP.HamiltonParameter
import ACSP.PureThree

/-! # Comparing the second parameters at all finite places -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

open scoped Quaternion
open IsLocalRing

theorem eisenstein_even (h : NoZeroDivisors ℍ[K,-1,-1]) {d : K} (nd : d ≠ 0)
    (even : SquareSize d) : EisensteinNorm d := by
  obtain ⟨r,e⟩ := even
  have nr : r ≠ 0 := by
    intro z
    exact nd (norm_eq_zero.mp (by simpa [z] using e))
  have size : ‖d/r^2‖ = 1 := by
    rw [norm_div,norm_pow,← e,div_self (norm_ne_zero_iff.mpr nd)]
  let u : O := ⟨_,of_norm_le v size.le⟩
  have unit := unit_of_bound v (x := u) size.ge
  have := (cube_data v h).1
  have := LocalHamilton.henselian v
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  obtain ⟨x,y,eq⟩ := LocalHamilton.norm_unit unit.unit
  have p := congrArg (O).subtype eq
  rw [LocalHamilton.binary_map] at p
  change x.val^2-x.val*y.val+y.val^2 = d/r^2 at p
  have q := (eq_div_iff (pow_ne_zero 2 nr)).mp p
  refine ⟨(x.val-y.val/2)*r,(y.val/2)*r,?_⟩
  linear_combination q

theorem odd_parameter (h : NoZeroDivisors ℍ[K,-1,-1]) {d : K} (nd : d ≠ 0)
    (div : NoZeroDivisors ℍ[K,-3,-d]) : ¬ SquareSize d := by
  intro e
  have ev : SquareSize (-d) := by unfold SquareSize; rw [norm_neg]; exact e
  exact (split_iff d).mpr (eisenstein_even v h (neg_ne_zero.mpr nd) ev) div

theorem local_ratio {d : K} (nd : d ≠ 0)
    (h : NoZeroDivisors ℍ[K,-3,-d] ↔ NoZeroDivisors ℍ[K,-1,-1]) :
    EisensteinNorm (2/d) := by
  have hh := same_division (hamilton_change (K)).some
  by_cases div : NoZeroDivisors ℍ[K,-1,-1]
  · have o := odd_parameter v div nd (h.mpr div)
    have p := odd_parameter v div two_ne_zero (hh.mpr div)
    exact eisenstein_even v div (div_ne_zero two_ne_zero nd)
      (((parity v nd two_ne_zero).resolve_left o).resolve_left p)
  exact ((split_iff d).mp (mt h.mp div)).ratio ((split_iff 2).mp (mt hh.mp div)) nd

end
end ACSP.LocalQuaternion

