import ACSP.FiniteBettiLocalization
import ACSP.FixedLocalization

/-! # Principal invariants on the adelic quotient of the polarized domain

Away from the auxiliary prime take any compact open subgroup. The archimedean bounds give proper discontinuity,
and torsion freeness follows at the auxiliary prime.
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

omit [Fact t.Prime] in
theorem integral_level :
    IntegralAway t δ (pullLevel t H (M).base).toSubgroup := by
  have mem (g : GU H) (hg : δ g ∈ (pullLevel t H (M).base).toSubgroup) :
      (M).diag g ∈ ((M).base ⊓ (M).base).toSubgroup := by
    have h : awayEquiv t H (δ g) ∈ (M).base := hg
    rw [away_diagonal] at h
    exact ⟨h,h⟩
  exact ⟨fun x hx => ((M).small_integral (M).base).multiplier x (mem x hx),
    fun x hx => ((M).small_integral (M).base).entries x (mem x hx)⟩

variable [Fintype I] [Nonempty I] [Field k]

set_option maxHeartbeats 1400000 in
theorem principal_descent {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (Y : Domain (GU A.val)) (ctr : ContractibleSpace Y.D)
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ) (tk : (t:k) ≠ 0)
    (U : OpenSubgroup (awayGroup t A.val))
    (cp : IsCompact (U : Set (awayGroup t A.val))) :
    let _ : MulAction (GU A.val) ((awayGroup t A.val) ⧸ U.toSubgroup) :=
      Cosets.left (diagonalAway t A.val) U.toSubgroup
    (Copies.cohomology ((atSplit τ (fun _ => 1)).comp (GU A.val).subtype)
      ((awayGroup t A.val) ⧸ U.toSubgroup) Y.D k).Descent := by
  intro act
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
  exact Copies.descent tk

end
end ACSP.Picard.Sim.Away.Quadratic
