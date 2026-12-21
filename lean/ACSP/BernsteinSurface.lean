import ACSP.BernsteinLocalization
import ACSP.DoubleQuotientDescent
import ACSP.FixedSeparation

/-! # The ordinary Bernstein centre on the polarized double quotient -/
namespace ACSP.Picard.Sim.Ball
open Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A B : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k A} {T : PullSystem t I k B}

theorem FiniteComparison.reflect_separation (f : FiniteComparison S T)
    (sep : T.separatesDistinct) : S.separatesDistinct := by
  intro m χ lc reg
  apply (sep m χ lc reg).mono
  intro q h x V _ _ σ sm irr y D eq fix
  obtain ⟨J,fin,a,c,n,ad,zero,live⟩ :=
    h (f.map q (full_neat_pro q) x) σ sm irr y D eq fix
  refine ⟨J,fin,a,c,n,ad,f.injective n (full_neat_pro n) ?_,live⟩
  rw [map_sum,map_zero]
  simp only [map_smul,f.natural _ _ (full_neat_pro q)]
  exact zero

end
end ACSP.Picard.Sim.Ball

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

def bernsteinAtLevels (tk : (t:k) ≠ 0) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    ∀ d : (DoubleCosets.cohomology (diagonalAway t H)
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) U.toSubgroup Y.D k).restriction.Descent,
      d.bernsteinVanishing tk

set_option maxHeartbeats 1500000 in
theorem separated_of_bernstein [Nonempty I] {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (Y : Domain (GU A.val)) (ctr : ContractibleSpace Y.D)
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ) (tk : (t:k) ≠ 0)
    (van : bernsteinAtLevels t A.val tk τ Y) :
    separated t A.val k τ Y := by
  obtain ⟨W,h⟩ := van
  refine ⟨W,?_⟩
  intro U le cp
  let _ : MulAction (GU A.val) ((awayGroup t A.val) ⧸ U.toSubgroup) :=
    Cosets.left (diagonalAway t A.val) U.toSubgroup
  have d := double_quotient_descent t (A := A) Y ctr bounds cov tk U cp
  exact (DoubleCosets.comparison (diagonalAway t A.val)
    ((atSplit τ (fun _ => 1)).comp (GU A.val).subtype) U.toSubgroup
    (fun _ _ => rfl) Y.D k).reflect_separation (d.separates_bernstein tk (h U le cp d))

end
end ACSP.Picard.Sim.Away.Quadratic
