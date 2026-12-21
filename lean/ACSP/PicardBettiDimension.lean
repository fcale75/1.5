import ACSP.DescentDimension
import ACSP.DescentShimura
import ACSP.SurfaceClassNumber

/-! # Finite dimension of the first cohomology of the adelic double quotient

Only finite class number and finite generation at one arithmetic level
enter. The coefficients can be an infinite field. -/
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



open DoubleCosets Singular
set_option maxHeartbeats 2600000 in
theorem betti_dimension [Nonempty I] {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (Y : Domain (GU A.val)) (ctr : ContractibleSpace Y.D)
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ)
    (arith : ArithmeticFiniteness ((diagonalAway t A.val).prod
      ((atSplit τ (fun _ => 1)).comp (GU A.val).subtype)))
    (U : OpenSubgroup (awayGroup t A.val)) (cp : IsCompact (U : Set (awayGroup t A.val)))
    (q : ℕ) :
    FiniteDimensional k (Singular.H1 (DoubleCosets.Space (diagonalAway t A.val)
      ((atSplit τ (fun _ => 1)).comp (GU A.val).subtype)
      U.toSubgroup Y.D (LocalLevel.principal t I q)) k) := by
  let _ : MulAction (GU A.val) ((awayGroup t A.val) ⧸ U.toSubgroup) :=
    Cosets.left (diagonalAway t A.val) U.toSubgroup
  let r := (atSplit τ (fun _ => 1)).comp (GU A.val).subtype
  let X := (awayGroup t A.val) ⧸ U.toSubgroup
  have : IsTopologicalGroup (awayGroup t A.val) :=
    (awayEquiv t A.val).toHomeomorph.isInducing.isTopologicalGroup (awayEquiv t A.val)
  have hp : ProperlyDiscontinuousSMul (GU A.val) (Copies r X Y.D 0) :=
    (integral_level t A.val).proper_of_bounds (H := A) cov bounds cp
      (pullLevel t A.val (full t A.val).base).isOpen
  let _ : ∀ q, ProperlyDiscontinuousSMul (GU A.val) (Copies r X Y.D q) :=
    fun q => Copies.proper q
  have free : Cosets.Free (diagonalAway t A.val) (atSplit τ (fun _ => 1)) U.toSubgroup :=
    Cosets.free_split _ _ _ _ (Classical.arbitrary I)
  let _ : ∀ q, IsCancelSMul (GU A.val) (Copies r X Y.D q) :=
    fun q => free.cancel q (by infer_instance)
  have : FiniteDimensional k
      (DescentClasses (GU A.val) (DoubleCosets.Label (diagonalAway t A.val) r U.toSubgroup
        (LocalLevel.principal t I q)) k) :=
    DescentClasses.finiteDimensional k (arith.orbits (U := U.toSubgroup) U.isOpen _)
      (fun w => arith.stabilizer (U := U.toSubgroup) U.isOpen cp w.out)
  exact FiniteDimensional.of_injective _
    ((descentComparison (D := Y.D) (diagonalAway t A.val) r U.toSubgroup
      (fun _ _ => rfl) k).injective q (full_neat_pro q))

end
end ACSP.Picard.Sim.Away.Quadratic
