import ACSP.InertialEulerFactors
import ACSP.IntegralHaarCoefficient

/-! # The local functional equation in terms of a complex inertial parameter -/
namespace ACSP.OddDivision
open MeasureTheory NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open LocalInertia
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [NormedDivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
variable [MeasurableSpace A] (μ : Measure A)

attribute [local instance] InertialData.group InertialData.finite
namespace LocalFactors

/-- Write the Frobenius operators in bases of the two Euler spaces. -/
def realizes {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (D : InertialData K) (P Q : Polynomial ℂ) : Prop :=
  let n := Module.finrank ℂ D.dual
  ∃ (T : Matrix (Fin D.dim) (Fin D.dim) ℂ) (T' : Matrix (Fin n) (Fin n) ℂ),
    P = T.charpoly.reverse ∧ Q = T'.charpoly.reverse

theorem matrix_degree {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    T.charpoly.reverse.natDegree ≤ n := by
  have h : T.charpoly.reverse.natDegree ≤ T.charpoly.natDegree :=
    Polynomial.natDegree_reflect_le.trans (by rw [max_self])
  rwa [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] at h

theorem bounds {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (D : InertialData K) {P Q : Polynomial ℂ} (h : realizes D P Q) :
    P.coeff 0 = 1 ∧ Q.natDegree ≤ D.dim := by
  obtain ⟨T,T',rfl,rfl⟩ := h
  constructor
  · rw [Polynomial.coeff_zero_reverse]
    exact T.charpoly_monic
  · exact (matrix_degree T').trans (Monodromy.dual_bound (inertiaColumns D.σ) D.N D.comm)

end LocalFactors

/-- The two Frobenius operators are needed only on the spaces entering
the two Euler factors. Their eigenvalues play no role. -/
def parameterEquation (b : A → ℂ) (D : InertialData (v.adicCompletion F)) : Prop :=
  ∃ (ψ : Kᵥ →+ Additive ℂˣ) (P Q : Polynomial ℂ) (ε : ℂ),
    LocalFactors.realizes D P Q ∧
    (∀ z ∈ Oᵥ, ψ z = 0) ∧ (∃ z, traceCharacter C ψ z ≠ 0) ∧ ε ≠ 0 ∧
    ∀ f, principalTest μ f →
      {z : ℂ | z ≠ 0 ∧
        Q.eval ((v.asIdeal.absNorm : ℂ)⁻¹ * z⁻¹) *
          (∫ y, dualIntegrand C μ ψ f b z y ∂μ) =
        z^D.conductor * P.eval z * (ε * ∫ x, directIntegrand C f b z x ∂μ)}.Infinite

set_option maxHeartbeats 400000 in
theorem parameterEquation.integrals {b : A → ℂ} {D : InertialData (v.adicCompletion F)}
    (eq : parameterEquation C μ b D) : integralEquation C μ b D.conductor D.dim := by
  obtain ⟨ψ,P,Q,ε,fac,triv,nt,ne,h⟩ := eq
  obtain ⟨hp,hq⟩ := LocalFactors.bounds D fac
  exact ⟨ψ,P,Q,ε,triv,nt,hp,hq,ne,h⟩

end
end ACSP.OddDivision
