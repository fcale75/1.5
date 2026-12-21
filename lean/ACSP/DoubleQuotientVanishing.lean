import ACSP.FullFiniteVanishing
import ACSP.DoubleQuotientDescent
import ACSP.FullShimura
import ACSP.LevelSpectrum

/-! # Finite Hecke localization on the double quotient and tower vanishing

The action on singular H¹ at a principal level is the specialization of
the smooth centre in the Hecke algebra at that level. Its agreement with
the action on invariants is used in LevelSpectrum.vanishing_iff.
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

def finiteQuotientVanishing (P : SpectralData t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    ∀ d : (DoubleCosets.cohomology (diagonalAway t H)
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) U.toSubgroup Y.D k).restriction.Descent,
      (LevelSpectrum.ofSpectral P).vanishing d

set_option maxHeartbeats 1300000 in
theorem finiteQuotient_iff [Nonempty I] {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (Y : Domain (GU A.val)) (ctr : ContractibleSpace Y.D)
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ) (tk : (t:k) ≠ 0)
    (P : SpectralData t I k) :
    finiteQuotientVanishing t A.val P τ Y ↔ fullTowerVanishing t A.val P τ Y := by
  constructor
  · rintro ⟨W,h⟩
    refine ⟨W,?_⟩
    intro U le cp
    have d := double_quotient_descent t (A := A) Y ctr bounds cov tk U cp
    exact (LocalTower.vanishes_iff_finite _ P d).mpr
      ((LevelSpectrum.vanishing_iff d P).mp (h U le cp d))
  rintro ⟨W,h⟩
  refine ⟨W,?_⟩
  intro U le cp d
  exact (LevelSpectrum.vanishing_iff d P).mpr
    ((LocalTower.vanishes_iff_finite _ P d).mp (h U le cp))

end
end ACSP.Picard.Sim.Away.Quadratic
