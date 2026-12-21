import ACSP.IntegralSpecialCompact
import ACSP.ArithmeticClassNumber

/-! # The two arithmetic finiteness inputs for the unitary surface -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Ball DoubleCosets
open scoped Matrix NumberField.AdeleRing
noncomputable section
variable {F I : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
attribute [local instance] hausdorff disconnected_space
variable (t : ℕ) [Fact t.Prime] (H : Mat (QuadraticAlgebra F a 0))
local notation "G" => awayGroup t H
local notation "M" => full t H
variable [Finite I]

def surfaceLevel (I : Type) [Finite I] (n : ℕ) :
    OpenSubgroup (awayGroup t H × GroupAt ℚ_[t] I) where
  toSubgroup := (pullLevel t H (M).base).toSubgroup.prod (fullLevel t I n)
  isOpen' := (pullLevel t H (M).base).isOpen.prod (full_open n)

theorem surfaceLevel_compact (I : Type) [Finite I] (n : ℕ) :
    IsCompact (surfaceLevel t H I n : Set (awayGroup t H × GroupAt ℚ_[t] I)) :=
  (pullLevel_compact t H le_rfl).prod (isCompact_iff_compactSpace.mpr (full_compact n))

/-- The ordinary class number at the fixed level of depth zero. -/
def classNumber (τ : I → E →+* ℚ_[t]) : Prop :=
  let ι := (diagonalAway t H).prod ((atSplit τ (fun _ => 1)).comp (GU H).subtype)
  Finite (DoubleCoset.Quotient (ι.range : Set (awayGroup t H × GroupAt ℚ_[t] I)) (surfaceLevel t H I 0).toSubgroup)

set_option maxHeartbeats 1300000 in
theorem classNumber.arithmetic [IsTotallyReal F] [Nonempty I]
    {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (ha : ∀ ν : F →+* ℝ, ν a < 0) (cov : Covers τ)
    (fg : Group.FG (integralSpecial A.val)) (cn : classNumber t A.val τ) :
    ArithmeticFiniteness ((diagonalAway t A.val).prod
      ((atSplit τ (fun _ => 1)).comp (GU A.val).subtype)) := by
  have : IsTopologicalGroup (awayGroup t A.val) :=
    (awayEquiv t A.val).toHomeomorph.isInducing.isTopologicalGroup (awayEquiv t A.val)
  obtain ⟨n,le⟩ := (integral_level t A.val).subgroup_integral (H := A) cov ha
  obtain ⟨S,sc,hs⟩ := away_bound t A.val
  obtain ⟨V,vc,hv⟩ := split_bound t A.val τ
  exact ArithmeticFiniteness.of_class_number _ (integralSpecial A.val)
    (surfaceLevel t A.val I 0).toSubgroup (surfaceLevel_compact t A.val I 0) cn
    (sc.prod vc) (fun x hx => ⟨hs x hx,hv x hx⟩)
    (surfaceLevel t A.val I n) (surfaceLevel_compact t A.val I n) le

end
end ACSP.Picard.Sim.Away.Quadratic
