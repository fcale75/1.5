import ACSP.WildBettiLocalization
import ACSP.PicardWildTraces

/-! # Finite principal levels on the adelic quotient of the ball -/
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

def wildAtLevels (P : WildTraceCenter t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    ∀ d : (DoubleCosets.cohomology (diagonalAway t H)
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) U.toSubgroup Y.D k).restriction.Descent,
      P.finiteVanishing d


open Singular

set_option maxHeartbeats 1700000 in
theorem wild_levels_iff [Nonempty I] {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (K : Type) [Field K] [Finite K] [Algebra K k] [Algebra.IsAlgebraic K k]
    (Y : Domain (GU A.val)) (ctr : ContractibleSpace Y.D)
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ) (tk : (t:k) ≠ 0)
    (P : WildTraceCenter t I k) :
    wildAtLevels t A.val P τ Y ↔ wildTraceLocalized t A.val P τ Y := by
  let r := (atSplit τ (fun _ => 1)).comp (GU A.val).subtype
  let δ₀ := diagonalAway t A.val
  have level (U : OpenSubgroup (awayGroup t A.val)) (cp : IsCompact (U : Set (awayGroup t A.val))) :
      let _ : MulAction (GU A.val) ((awayGroup t A.val) ⧸ U.toSubgroup) :=
        Cosets.left δ₀ U.toSubgroup
      ∀ e : (DoubleCosets.cohomology δ₀ r U.toSubgroup Y.D k).restriction.Descent,
        P.finiteVanishing e ↔ P.vanishes (Copies.cohomology r
          ((awayGroup t A.val) ⧸ U.toSubgroup) Y.D k) := by
    intro action e
    let f := DoubleCosets.comparison δ₀ r U.toSubgroup (fun _ _ => rfl) Y.D k
    have d := principal_descent t (A := A) Y ctr bounds cov tk U cp
    apply P.finite_iff K f d e
    intro q x
    exact ⟨pullback (DoubleCosets.joinMap δ₀ r U.toSubgroup (fun _ _ => rfl) q) k x,
      DoubleCosets.right_inverse δ₀ r U.toSubgroup (fun _ _ => rfl) q x⟩
  constructor
  · rintro ⟨W,h⟩
    refine ⟨W,?_⟩
    intro U le cp
    have e := double_quotient_descent t (A := A) Y ctr bounds cov tk U cp
    exact (level U cp e).mp (h U le cp e)
  rintro ⟨W,h⟩
  exact ⟨W,fun U le cp e => (level U cp e).mpr (h U le cp)⟩

end
end ACSP.Picard.Sim.Away.Quadratic
