import ACSP.QuadraticBetti
import ACSP.BettiHecke

/-! # Finite-level localization for the polarized tower

The compatibility of the spectral action with principal series is
part of the local data. Vanishing is tested on ordinary singular
cohomology at arbitrarily deep finite principal levels.
-/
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

def finiteLocalized (P : SpectralData t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
    PullSystem.Descent.heckeVanishing (Copies.cohomology
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) ((G) ⧸ U.toSubgroup) Y.D k) P

set_option maxHeartbeats 1500000 in
theorem finite_localized_iff [Nonempty I] {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (Y : Domain (GU A.val)) (ctr : ContractibleSpace Y.D)
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ) (tk : (t:k) ≠ 0)
    (P : SpectralData t I k) :
    finiteLocalized t A.val P τ Y ↔ localized t A.val P τ Y := by
  constructor
  · rintro ⟨W,h⟩
    refine ⟨diagonalAway t A.val,(diagonal_iff t A.val _).mpr rfl,W,?_⟩
    intro U le cp
    let _ : MulAction (GU A.val) ((awayGroup t A.val) ⧸ U.toSubgroup) :=
      Cosets.left (diagonalAway t A.val) U.toSubgroup
    have d := principal_descent t (A := A) Y ctr bounds cov tk U cp
    exact ((d.hecke_iff P).trans (d.finite_iff P)).mp (h U le cp)
  rintro ⟨f,hf,W,h⟩
  rw [(diagonal_iff t A.val f).mp hf] at h
  refine ⟨W,?_⟩
  intro U le cp
  let _ : MulAction (GU A.val) ((awayGroup t A.val) ⧸ U.toSubgroup) :=
    Cosets.left (diagonalAway t A.val) U.toSubgroup
  have d := principal_descent t (A := A) Y ctr bounds cov tk U cp
  exact ((d.hecke_iff P).trans (d.finite_iff P)).mpr (h U le cp)

end
end ACSP.Picard.Sim.Away.Quadratic
