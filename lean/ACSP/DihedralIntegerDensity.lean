import ACSP.DihedralLocalCoordinates
import ACSP.IntegralAdeleApproximation

/-! # Rational integers in the completion and in the intersection of all completions -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {p : ℕ} [Fact p.Prime]
open NumberField IsDedekindDomain Topology Arithmetic QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (B : QuaternionModel ℚ D) (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => B.completed v
namespace Coordinates


def scalarMap {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    F →+* w.adicCompletion F := algebraMap F _

theorem integer_test (x : ℚ) : (∃ n : ℤ, (n : ℚ) = x) ↔
    ∀ w : HeightOneSpectrum (𝓞 ℚ), scalarMap w x ∈ w.adicCompletionIntegers ℚ := by
  constructor
  · rintro ⟨n,rfl⟩ w
    rw [map_intCast]
    exact intCast_mem _ _
  intro h
  obtain ⟨z,rfl⟩ := (Principal.integer_iff _).mpr h
  exact ⟨Rat.ringOfIntegersEquiv z,Rat.ringOfIntegersEquiv_apply_coe z⟩

theorem integer_approximation (x : Kᵥ) (hx : x ∈ Oᵥ) :
    x ∈ closure (Set.range (fun n : ℤ => (n : Kᵥ))) := by
  apply _root_.mem_closure_iff.mpr
  intro U op h
  obtain ⟨y,hy,away⟩ := SplitApprox.scalar v (U ∩ (Oᵥ : Set Kᵥ))
    (op.inter (Valued.isOpen_integer _)) ⟨x,h,hx⟩
  have all : ∀ w : HeightOneSpectrum (𝓞 ℚ), scalarMap w y ∈ w.adicCompletionIntegers ℚ := by
    intro w
    by_cases eq : w = v
    · subst w; exact hy.2
    exact away w eq
  obtain ⟨n,rfl⟩ := (integer_test y).mpr all
  exact ⟨scalarMap v n,hy.1,n,(map_intCast (scalarMap v) n).symm⟩

theorem tuple_approximation (x : Fin 4 → Kᵥ) (hx : ∀ i, x i ∈ Oᵥ) :
    x ∈ closure (Set.range (fun y : Fin 4 → ℤ => fun i => (y i : Kᵥ))) := by
  apply Metric.mem_closure_iff.mpr
  intro ε pos
  choose z hz using fun i => Metric.mem_closure_iff.mp (integer_approximation v _ (hx i)) ε pos
  choose y hy using fun i => (hz i).1
  exact ⟨z,⟨y,funext hy⟩,(dist_pi_lt_iff pos).mpr (fun i => (hz i).2)⟩

end Coordinates
end
end ACSP.Hermitian.Orders
