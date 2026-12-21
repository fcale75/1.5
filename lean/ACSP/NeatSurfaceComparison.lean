import ACSP.NeatFiniteComparison
import ACSP.FiniteSurfaceLocalization

/-! # From comparison on neat levels to the finite-level surface condition -/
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

def compared {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    (S : PullSystem t I k A) (P : SpectralData t I k) : Prop :=
  ∃ (B : ℕ → Type) (_inst : ∀ q, AddCommGroup (B q)) (_mod : ∀ q, Module k (B q))
    (T : PullSystem t I k B), Nonempty (FiniteComparison S T) ∧ P.vanishes T

theorem compared.finite {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    {S : PullSystem t I k A} {P : SpectralData t I k} (d : S.Descent) (v : compared t S P) :
    PullSystem.Descent.heckeVanishing S P := by
  obtain ⟨B,ad,mo,T,⟨f⟩,van⟩ := v
  obtain ⟨C,h⟩ := f.transfer d van
  exact C.finite_vanishing P h

def comparedAtSmallLevels (P : SpectralData t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
    compared t (Copies.cohomology
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) ((G) ⧸ U.toSubgroup) Y.D k) P

set_option maxHeartbeats 1500000 in
theorem finite_of_compared [Nonempty I] {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (Y : Domain (GU A.val)) (ctr : ContractibleSpace Y.D)
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ) (tk : (t:k) ≠ 0)
    {P : SpectralData t I k} (van : comparedAtSmallLevels t A.val P τ Y) :
    finiteLocalized t A.val P τ Y := by
  obtain ⟨W,b⟩ := van
  refine ⟨W,?_⟩
  intro U le cp
  let _ : MulAction (GU A.val) ((awayGroup t A.val) ⧸ U.toSubgroup) :=
    Cosets.left (diagonalAway t A.val) U.toSubgroup
  have d := principal_descent t (A := A) Y ctr bounds cov tk U cp
  exact compared.finite t d (b U le cp)

end
end ACSP.Picard.Sim.Away.Quadratic

