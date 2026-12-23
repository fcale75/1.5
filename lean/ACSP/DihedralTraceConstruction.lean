import ACSP.DihedralTraceFrame

/-! # The trace construction with the canonical action of the rational algebra -/
namespace ACSP.Hermitian.Trace
open NumberField Module QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {F D E : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra ℚ D] [DivisionRing E] [StarRing E] [Algebra F E]
    (R : QuaternionModel ℚ D) (B : QuaternionModel F E)
local notation "T" => Algebra.trace ℚ F
local notation "ι" => algebraMap ℚ F
local notation "d₀" => algebraMap ℚ D
local notation "e₀" => algebraMap F E
variable {R B} (M : BaseChange R B)
open QuaternionModel
variable {V : Type} [AddCommGroup V] [Module E V] (H : Form E V)

abbrev overRationals : Module D V := Module.compHom V (embed M)

theorem scalar_action (x : D) (y : V) :
    letI : Module D V := overRationals (V := V) M
    x • y = embed M x • y := rfl

def rationalForm :=
  letI : Module D V := overRationals (V := V) M
  traced M H (scalar_action M)

def auxiliaryGroup :=
  letI : Module D V := overRationals (V := V) M
  auxiliary M H (scalar_action M)

variable [IsTotallyReal F] [FiniteDimensional E V]
    {σ : F →+* ℝ} {u : V} {a : F}
    (sig : Signature H σ u a)
    {L₀ L₁ : Submodule E V}
    (left : PositiveOn H σ L₀) (right : PositiveOn H σ L₁) (sep : Separated H σ L₀ L₁)

include sig left right sep in
theorem two_reflections (defi : R.definite) (sur : R.NormTheorem)
    (size : 3 ≤ finrank E V) :
    letI : Module D V := overRationals (V := V) M
    letI : CharZero D := (RingHom.charZero_iff (algebraMap ℚ D).injective).mp inferInstance
    ∃ P : (rationalForm M H).addedLine.UnitPair,
      Nonempty (P.Frame (finrank ℚ F * finrank E V - 2)) ∧
      (∀ g : H.group, (∀ x ∈ L₀, g.val x = x) →
        Commute (auxiliaryGroup M H g) P.s₀) ∧
      (∀ g : H.group, (∀ x ∈ L₁, g.val x = x) →
        Commute (auxiliaryGroup M H g) (P.U * P.s₀)) := by
  let : Module D V := overRationals (V := V) M
  let : CharZero D := (RingHom.charZero_iff (algebraMap ℚ D).injective).mp inferInstance
  have h := Nat.le_mul_of_pos_left (finrank E V) (finrank_pos (R := ℚ) (M := F))
  have d : 2 + (finrank ℚ F * finrank E V - 2) = finrank ℚ F * finrank E V := by omega
  obtain ⟨A⟩ := trace_frame M (scalar_action M) sig left right sep defi sur d
  exact ⟨A.pair,⟨A.frame⟩,A.first_commutes M (scalar_action M),
    A.second_commutes M (scalar_action M)⟩

end
end ACSP.Hermitian.Trace
