import ACSP.HeckeIdealVanishing
import ACSP.BernsteinSurface

/-! # The ordinary cohomology of the Picard surface at maximal Hecke ideals -/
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

def idealsAtLevels (spec : WildTraceCenter t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    ∀ d : (DoubleCosets.cohomology (diagonalAway t H)
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) U.toSubgroup Y.D k).restriction.Descent,
      d.vanishesAbove spec

set_option maxHeartbeats 1500000 in
theorem separated_of_ideals [Nonempty I] {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (L : Type) [Field L] [Finite L] [Algebra L k] [Algebra.IsAlgebraic L k] [IsAlgClosed k]
    (Y : Domain (GU A.val)) (ctr : ContractibleSpace Y.D)
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ) (tk : (t:k) ≠ 0)
    (spec : WildTraceCenter t I k) (van : idealsAtLevels t A.val spec τ Y) :
    separated t A.val k τ Y := by
  obtain ⟨W,h⟩ := van
  refine ⟨W,?_⟩
  intro U le cp
  let _ : MulAction (GU A.val) ((awayGroup t A.val) ⧸ U.toSubgroup) :=
    Cosets.left (diagonalAway t A.val) U.toSubgroup
  have d := double_quotient_descent t (A := A) Y ctr bounds cov tk U cp
  exact (DoubleCosets.comparison (diagonalAway t A.val)
    ((atSplit τ (fun _ => 1)).comp (GU A.val).subtype) U.toSubgroup
    (fun _ _ => rfl) Y.D k).reflect_separation (d.separates_of_ideals spec L tk (h U le cp d))

end
end ACSP.Picard.Sim.Away.Quadratic

