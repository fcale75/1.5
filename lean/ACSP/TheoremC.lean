import ACSP.DihedralRationalModels

/-! # Theorem C and the signed dihedral quotient over a totally real field

State prime discriminant directly on tensor products of the rational algebra.
Neither a choice of generators nor an auxiliary lattice is part of the data.
-/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.QuaternionModel Hermitian.Trace Module Kernel Topology
open NumberField IsDedekindDomain Inversion Inversion.ProjectivePair.Cech Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
attribute [local instance 2000] MulOpposite.instAlgebra
noncomputable section
open scoped TensorProduct
attribute [local instance 2100] HeightOneSpectrum.instAlgebraAdicCompletion
variable {r : ℕ} [Fact r.Prime] [Fact (2 < r)] {k : Type} [Field k] [CharP k r]
    [IsAlgClosed k] {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    (fixD : ScalarFixed ℚ D) (rankD : finrank ℚ D = 4) (real : RealDivision ℚ D)
    (ram : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      NoZeroDivisors (v.adicCompletion ℚ ⊗[ℚ] D) ↔ (r : 𝓞 ℚ) ∈ v.asIdeal)
    {inv : AbelianInvariants k} (inputs : RationalInputs r k inv)
    [Algebra (ZMod r) k] [Algebra.IsAlgebraic (ZMod r) k]
    (omitQ : OmittedSplit ℚ)
    {V : Type} [AddCommGroup V]
open IntegralRows Principal

include fixD rankD real ram inputs omitQ

set_option maxHeartbeats 3400000 in
theorem dihedral {F E : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing E] [StarRing E] [Algebra F E] [Module Eᵐᵒᵖ V]
    (fix : ScalarFixed F E) (base : E ≃ₐ[F] F ⊗[ℚ] D)
    (H : RightForm E V) {σ : F →+* ℝ} (sig : H.signature σ) (size : 3 ≤ finrank Eᵐᵒᵖ V)
    (omitF : OmittedSplit F) (mp : TheoremB.allPlacesC F) : Conclusion H σ r := by
  let R := (fixD.exists_model rankD).some
  have hr := R.definite_iff_tensor.mpr real
  have places := fun v => (R.divisionAt_iff_tensor v).trans (ram v)
  have : NeZero (2 : k) := by
    have lt := Fact.out (p := 2 < r)
    refine ⟨fun z => lt.not_ge (Nat.le_of_dvd (by decide) ?_)⟩
    exact (CharP.cast_eq_zero_iff k r 2).mp (by simpa using z)
  exact right_tensor hr places inputs (ZMod r) H fix base sig size omitQ omitF mp

set_option maxHeartbeats 3300000 in
theorem acsp_not_csp [Module Dᵐᵒᵖ V]
    (H : RightForm D V) {σ : ℚ →+* ℝ} (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ V)
    (A : Type) [CommRing A] [HopfAlgebra ℤ A] [Algebra.FiniteType ℤ A]
    (model : AffineGroup.matrixModel A (definingAction H.left)) :
    let C := AffineGroup.congruenceKernel A
    Nonempty (Ab C ≃ₜ+ ZMod 2) ∧ Finite (Ab C) ∧ Infinite C ∧
      ∃ q : C →* Target r, Continuous q ∧ Function.Surjective q := by
  let R := (fixD.exists_model rankD).some
  have hr := R.definite_iff_tensor.mpr real
  have places := fun v => (R.divisionAt_iff_tensor v).trans (ram v)
  exact rational_models hr places inputs H sig size A model omitQ

end
end ACSP.Arithmetic.Dihedral
