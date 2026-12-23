import ACSP.DihedralProjectionTrace

/-! # The two reflections for a prescribed pair of disjoint subspaces -/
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
variable {V : Type} [AddCommGroup V] [Module E V] {H : Form E V}
    [Module D V] (compat : ∀ (x : D) (y : V), x • y = embed M x • y)
open QuaternionModel Isotropic
variable [IsTotallyReal F] {σ : F →+* ℝ} {u : V} {a : F}
    (sig : Signature H σ u a)
local notation "H₀" => traced M H compat
variable {L₀ L₁ : Submodule E V} (left : PositiveOn H σ L₀)
    (right : PositiveOn H σ L₁) (sep : Separated H σ L₀ L₁)
local notation "L₀'" => restrictSpace M compat L₀
local notation "L₁'" => restrictSpace M compat L₁
variable [CharZero D] [FiniteDimensional E V]

structure Adapted (L₀ L₁ : Submodule E V) (m : ℕ) where
  pair : (traced M H compat).addedLine.UnitPair
  frame : pair.Frame m
  first : pair.first.1 ∈ L₀
  zero : pair.first.2 = 0
  second : pair.second.1 ∈ L₁

variable {m : ℕ}

omit [FiniteDimensional E V] [IsTotallyReal F] in
theorem Adapted.first_commutes (A : Adapted M (H := H) compat L₀ L₁ m)
    (g : H.group) (fix : ∀ x ∈ L₀, g.val x = x) :
    Commute (auxiliary M H compat g) A.pair.s₀ :=
  A.pair.first_commutes _ (Prod.ext (fix _ A.first) rfl)

omit [FiniteDimensional E V] [IsTotallyReal F] in
theorem Adapted.second_commutes (A : Adapted M (H := H) compat L₀ L₁ m)
    (g : H.group) (fix : ∀ x ∈ L₁, g.val x = x) :
    Commute (auxiliary M H compat g) (A.pair.U * A.pair.s₀) := by
  rw [A.pair.product_cancel]
  exact A.pair.second_commutes _ (Prod.ext (fix _ A.second) rfl)

include sig left right sep in
theorem trace_frame (defi : R.definite) (sur : R.NormTheorem)
    (dim : 2 + m = finrank ℚ F * finrank E V) :
    Nonempty (Adapted M (H := H) compat L₀ L₁ m) := by
  obtain ⟨fd,d⟩ := restricted_dimension M compat
  obtain ⟨v,c,h⟩ := auxiliary_signature M compat sig defi
  have w := trace_projection M compat sig left right sep
  obtain ⟨P,p,z,q⟩ := (H₀).projected_vectors R (L₀') (L₁') sur w
  have sz : 3 + m = finrank D (V × D) := by
    rw [finrank_prod,finrank_self,d]
    omega
  obtain ⟨f⟩ := Form.UnitPair.frame_exists R sur h P sz
  exact ⟨⟨P,f,p,z,q⟩⟩

end
end ACSP.Hermitian.Trace
