import ACSP.DihedralTensorModels

/-! # ACSP and failure of CSP over the rationals at odd prime discriminant -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.QuaternionModel Hermitian.Trace Module Kernel Topology
open NumberField IsDedekindDomain Inversion Inversion.ProjectivePair.Cech Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
attribute [local instance 2000] MulOpposite.instAlgebra
noncomputable section
variable {r : ℕ} [Fact r.Prime] [Fact (2 < r)] {k : Type} [Field k] [CharP k r]
    [IsAlgClosed k] {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {R : QuaternionModel ℚ D} (hr : R.definite)
    (ram : ∀ v : HeightOneSpectrum (𝓞 ℚ), R.divisionAt v ↔ (r : 𝓞 ℚ) ∈ v.asIdeal)
variable {inv : AbelianInvariants k} (inputs : RationalInputs r k inv)
    [Algebra (ZMod r) k] [Algebra.IsAlgebraic (ZMod r) k]
    {V : Type} [AddCommGroup V] [Module Dᵐᵒᵖ V] (H : RightForm D V)
    {σ : ℚ →+* ℝ} (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ V)
open IntegralRows Principal
open scoped TensorProduct

include hr ram inputs sig size in
set_option maxHeartbeats 2500000 in
theorem rational_geometry (omitQ : OmittedSplit ℚ) : Conclusion H σ r := by
  have : NeZero (2 : k) := by
    have lt := Fact.out (p := 2 < r)
    refine ⟨fun z => lt.not_ge (Nat.le_of_dvd (by decide) ?_)⟩
    exact (CharP.cast_eq_zero_iff k r 2).mp (by simpa using z)
  have M : BaseChange R R := ⟨by simp,by simp⟩
  exact right_base hr ram inputs (ZMod r) H R M sig size omitQ omitQ inputs.mp

variable (A : Type) [CommRing A] [HopfAlgebra ℤ A] [Algebra.FiniteType ℤ A]
    (model : AffineGroup.matrixModel A (definingAction H.left))
local notation "C" => AffineGroup.congruenceKernel A

include hr ram inputs sig size model in
set_option maxHeartbeats 3900000 in
theorem rational_models (omitQ : OmittedSplit ℚ) :
    Nonempty (Ab C ≃ₜ+ ZMod 2) ∧ Finite (Ab C) ∧ Infinite C ∧
      ∃ q : C →* Target r, Continuous q ∧ Function.Surjective q := by
  have h := rational_geometry hr ram inputs H sig size omitQ
  have real := R.definite_iff_tensor.mp hr
  have dim : finrank ℚ D = 4 := quaternion_rank (B := R)
  let w := opposite_prime R ram
  have div := (R.divisionAt_iff_tensor w.v).mp w.division
  have ab := TheoremB.odd_place H sig size R.scalarFixed dim real A model w.v w.odd div
    inputs.central inputs.mp inputs.surface
    (inputs.transfer _ (R.scalarFixed.definite dim real) _ _)
  exact ⟨ab.1,ab.2,Conclusion.quotient H A model h⟩

end
end ACSP.Arithmetic.Dihedral
