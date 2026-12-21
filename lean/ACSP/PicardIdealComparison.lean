import ACSP.HeckeSpectralComparison
import ACSP.PicardBettiDimension
import ACSP.HeckeIdealSurface
import ACSP.WildDoubleQuotient

/-! # Comparing Hecke and spectral vanishing on the Picard surface -/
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



open DoubleCosets Filter

theorem ideals_of_wild {τ : I → E →+* ℚ_[t]} {Y : Domain (GU H)}
    {P : WildTraceCenter t I k} (van : wildAtLevels t H P τ Y) :
    idealsAtLevels t H P τ Y := by
  obtain ⟨W,h⟩ := van
  exact ⟨W,fun U le cp d => d.above_of_finiteVanishing P (h U le cp d)⟩

set_option maxHeartbeats 2400000 in
theorem wild_iff_ideals [Nonempty I] {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (K : Type) [Field K] [Finite K] [Algebra K k] [Algebra.IsAlgebraic K k]
    (Y : Domain (GU A.val)) (ctr : ContractibleSpace Y.D)
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ)
    (arith : ArithmeticFiniteness ((diagonalAway t A.val).prod
      ((atSplit τ (fun _ => 1)).comp (GU A.val).subtype)))
    (P : WildTraceCenter t I k) :
    wildAtLevels t A.val P τ Y ↔ idealsAtLevels t A.val P τ Y := by
  refine ⟨ideals_of_wild t _,?_⟩
  rintro ⟨W,h⟩
  refine ⟨W,fun U le cp d => ?_⟩
  apply (d.vanishing_iff_above P K (Eventually.of_forall fun q => ?_)).mpr (h U le cp d)
  exact betti_dimension t (A := A) Y ctr bounds cov arith U cp q

set_option maxHeartbeats 2400000 in
theorem tower_iff_ideals [Nonempty I] {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (K : Type) [Field K] [Finite K] [Algebra K k] [Algebra.IsAlgebraic K k]
    (Y : Domain (GU A.val)) (ctr : ContractibleSpace Y.D)
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ) (tk : (t:k) ≠ 0)
    (arith : ArithmeticFiniteness ((diagonalAway t A.val).prod
      ((atSplit τ (fun _ => 1)).comp (GU A.val).subtype)))
    (P : WildTraceCenter t I k) :
    wildTraceLocalized t A.val P τ Y ↔ idealsAtLevels t A.val P τ Y :=
  (wild_levels_iff t (A := A) K Y ctr bounds cov tk P).symm.trans
    (wild_iff_ideals t (A := A) K Y ctr bounds cov arith P)

end
end ACSP.Picard.Sim.Away.Quadratic
