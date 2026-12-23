import ACSP.DihedralTracePerp

/-! # A single negative direction survives restriction of scalars -/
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

include sig in
theorem trace_signature (defi : R.definite) :
    ∃ (v : V) (c : ℚ), Signature (H₀) (algebraMap ℚ ℝ) v c := by
  obtain ⟨v,c,h,neg⟩ := choose_axis B sig
  refine ⟨v,T c,traced_length M H compat h.1,?_,?_,?_⟩
  · change (T c : ℝ) < 0
    exact_mod_cast neg
  · intro x nx perp r len
    change (0 : ℝ) < (r : ℝ)
    exact_mod_cast traced_perp M compat h defi neg x nx perp r len
  intro τ ne
  exact (ne (Subsingleton.elim _ _)).elim

include sig in
theorem auxiliary_signature (defi : R.definite) :
    ∃ (v : V) (c : ℚ), Signature (H₀).addedLine (algebraMap ℚ ℝ) (v,0) c := by
  obtain ⟨v,c,h⟩ := trace_signature M compat sig defi
  exact ⟨v,c,Form.added_signature R defi h⟩

end
end ACSP.Hermitian.Trace
