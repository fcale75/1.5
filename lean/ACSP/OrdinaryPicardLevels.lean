import ACSP.OrdinaryRealization
import ACSP.ConvolutionPicardLevels

/-! # Ordinary cohomology of the Picard surface at small away levels

The geometric calculation of vanishing can be made after fixing
the away level. The depth at the split prime need not be uniform
in the parameter. -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Ball
open scoped Matrix NumberField.AdeleRing
noncomputable section
variable {F I k : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
attribute [local instance] hausdorff disconnected_space
variable (t : ℕ) [Fact t.Prime] (H : Mat (QuadraticAlgebra F a 0))
local notation "G" => awayGroup t H
local notation "M" => full t H
local notation "δ" => diagonalAway t H
variable [Fintype I] [Field k]

variable (P : ParabolicCenter t I k) (τ : I → QuadraticAlgebra F a 0 →+* ℚ_[t]) (Y : Domain (GU H))


variable (L : Type) [Field L] [Algebra L k]

def ordinaryAtLevels : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    ∃ C : DoubleCosets.OrdinaryRealization (diagonalAway t H)
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) U.toSubgroup Y.D L,
      C.vanishing P

set_option maxHeartbeats 1600000 in
theorem ordinaryAtLevels.geometric (h : ordinaryAtLevels t H P τ Y L) :
    geometricAtLevels t H P τ Y := by
  obtain ⟨W,h⟩ := h
  refine ⟨W,?_⟩
  intro U le cp d
  obtain ⟨C,v⟩ := h U le cp
  exact (C.vanishing_iff P d).mp v

end
end ACSP.Picard.Sim.Away.Quadratic
