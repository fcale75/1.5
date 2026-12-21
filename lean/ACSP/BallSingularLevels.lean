import ACSP.BallSingularCenter

/-! # Ordinary H¹ of the Picard surface with its explicit Hecke action

The disappearance of the localized cohomology is the external input.
The covering hypothesis for the cochain formula follows from the
matrix bounds on the symmetric domain and torsion freeness. -/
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

def singularAtLevels (P : ParabolicCenter t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
    let r := (atSplit τ (fun _ => 1)).comp (GU H).subtype
    let X := (G) ⧸ U.toSubgroup
    ∀ [_hp : ∀ q, ProperlyDiscontinuousSMul (GU H) (Copies r X Y.D q)]
      [_hf : ∀ q, IsCancelSMul (GU H) (Copies r X Y.D q)],
      Copies.singularVanishing P r X Y.D

set_option maxHeartbeats 2200000 in
theorem separated_of_singular [Nonempty I] [IsAlgClosed k]
    {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (L : Type) [Field L] [Finite L] [Algebra L k] [Algebra.IsAlgebraic L k]
    (Y : Domain (GU A.val)) (ctr : ContractibleSpace Y.D)
    (bounds : MatrixBounds A.val Y.D) (cov : Covers τ) (tk : (t:k) ≠ 0)
    (P : ParabolicCenter t I k) (van : singularAtLevels t A.val P τ Y) :
    separated t A.val k τ Y := by
  obtain ⟨W,h⟩ := van
  refine ⟨W,?_⟩
  intro U le cp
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
  have d : (Copies.cohomology r X Y.D k).Descent := Copies.descent tk
  exact d.separates_of_ideals P.wild L tk (Copies.singularVanishing.above P d (h U le cp))

end
end ACSP.Picard.Sim.Away.Quadratic
