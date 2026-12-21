import ACSP.LevelSpectrum
import ACSP.SurfaceSeparation

/-! # Finite-level localization on the polarized quotient

The geometric input can be applied with the Hecke algebra at
each level separately. The comparison with principal invariants
needed to define this action is supplied by principal_descent.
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

def levelVanishing (P : LevelSpectrum t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
    ∀ d : (Copies.cohomology
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) ((G) ⧸ U.toSubgroup) Y.D k).Descent, P.vanishing d

theorem level_of_localized {τ : I → E →+* ℚ_[t]} {Y : Domain (GU H)}
    {P : SpectralData t I k} (h : finiteLocalized t H P τ Y) :
    levelVanishing t H (LevelSpectrum.ofSpectral P) τ Y := by
  obtain ⟨W,hW⟩ := h
  refine ⟨W,?_⟩
  intro U le cp
  let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
  intro action d
  exact (LevelSpectrum.vanishing_iff d P).mpr ((d.hecke_iff P).mp (hW U le cp))

set_option maxHeartbeats 1500000 in
theorem level_separated [Nonempty I] {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (Y : Domain (GU A.val)) (ctr : ContractibleSpace Y.D)
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ) (tk : (t:k) ≠ 0)
    {P : LevelSpectrum t I k} (h : levelVanishing t A.val P τ Y) :
    separated t A.val k τ Y := by
  obtain ⟨W,hW⟩ := h
  refine ⟨W,?_⟩
  intro U le cp
  let _ : MulAction (GU A.val) ((awayGroup t A.val) ⧸ U.toSubgroup) :=
    Cosets.left (diagonalAway t A.val) U.toSubgroup
  have d := principal_descent t (A := A) Y ctr bounds cov tk U cp
  exact P.separates d tk (hW U le cp d)

end
end ACSP.Picard.Sim.Away.Quadratic
