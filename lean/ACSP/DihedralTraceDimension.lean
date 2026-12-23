import ACSP.DihedralTraceSignature

/-! # Dimension of the space over the rational quaternion algebra -/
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
variable {V : Type} [AddCommGroup V] [Module E V] (H : Form E V)
    [Module D V] (compat : ∀ (x : D) (y : V), x • y = embed M x • y)

include B in
omit [NumberField F] in
theorem quaternion_rank : finrank F E = 4 := by
  rw [B.equiv.toLinearEquiv.finrank_eq,finrank_eq_four]

include compat in
theorem restricted_dimension [FiniteDimensional E V] :
    FiniteDimensional D V ∧ finrank D V = finrank ℚ F * finrank E V := by
  let : Module F V := Module.restrictScalars F E V
  let : IsScalarTower F E V := IsScalarTower.restrictScalars F E V
  let : Module ℚ V := Module.restrictScalars ℚ F V
  let : IsScalarTower ℚ F V := IsScalarTower.restrictScalars ℚ F V
  have scalar (q : ℚ) : embed M (d₀ q) = e₀ (ι q) :=
    DFunLike.congr_fun (Subsingleton.elim ((embed M).comp (d₀)) ((e₀).comp (ι))) q
  let : IsScalarTower ℚ D V := IsScalarTower.of_algebraMap_smul fun q x => by
    rw [compat,scalar]
    rfl
  let : FiniteDimensional F E := B.vector.finiteDimensional
  let : FiniteDimensional F V := Module.Finite.trans E V
  let : FiniteDimensional ℚ V := Module.Finite.trans F V
  refine ⟨Module.Finite.of_restrictScalars_finite ℚ D V,?_⟩
  have eq := (finrank_mul_finrank ℚ D V).trans (finrank_mul_finrank ℚ F V).symm
  rw [← finrank_mul_finrank F E V,quaternion_rank (B := R),quaternion_rank (B := B),
    ← mul_assoc,mul_comm (finrank ℚ F),mul_assoc] at eq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) eq

end
end ACSP.Hermitian.Trace
