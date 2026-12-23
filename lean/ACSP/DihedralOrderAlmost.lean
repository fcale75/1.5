import ACSP.DihedralCompletedOrder

/-! # At almost every prime the order has the standard integral coordinates -/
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


open Filter
open scoped NumberField.AdeleRing

theorem lift_eventual (z : (Fin 4 → ℚ) ≃ₗ[ℚ] (Fin 4 → ℚ)) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 ℚ) in cofinite, ∀ x : Fin 4 → w.adicCompletion ℚ,
      (∀ i, x i ∈ w.adicCompletionIntegers ℚ) →
        ∀ i, lift w z x i ∈ w.adicCompletionIntegers ℚ := by
  have h : ∀ᶠ w : HeightOneSpectrum (𝓞 ℚ) in cofinite, ∀ j i : Fin 4,
      scalarMap w (z (Pi.basisFun ℚ (Fin 4) j) i) ∈ w.adicCompletionIntegers ℚ :=
    eventually_all.mpr fun j => eventually_all.mpr fun i =>
      (algebraMap ℚ 𝔸ᶠ[ℚ] (z (Pi.basisFun ℚ (Fin 4) j) i)).eventually
  filter_upwards [h] with w hw
  intro x hx i
  exact Subring.sum_mem (w.adicCompletionIntegers ℚ).toSubring
    (fun j _ => mul_mem (hx j) (hw j i))

variable (S : StarSubalgebra ℤ D) (ord : IsOrder S.toSubalgebra)
include ord in
theorem order_eventual :
    ∀ᶠ w : HeightOneSpectrum (𝓞 ℚ) in cofinite,
      (completedOrder B w S : Set (B.completed w)) = IntegralCoefficients.lattice B w := by
  have := order_lattice S.toSubalgebra ord
  obtain ⟨b⟩ := order_basis B S.toSubalgebra ord
  let e := (Basis.extendOfIsLattice ℚ (M := S.toSubalgebra.toSubmodule) b).equivFun
  let z := B.vector.trans e
  filter_upwards [lift_eventual z,lift_eventual z.symm] with w f g
  rw [show (completedOrder B w S : Set (B.completed w)) = _ from
    order_closure B w (L := S.toSubalgebra.toSubmodule) b,IntegralCoefficients.preimage]
  ext x
  let y := IntegralCoefficients.homeo B w x
  change (∀ i, lift w z y i ∈ w.adicCompletionIntegers ℚ) ↔
    (∀ i, y i ∈ w.adicCompletionIntegers ℚ)
  refine ⟨fun h => ?_,f y⟩
  have a := g _ h
  rw [lift_left w z y] at a
  exact a

end Coordinates
end
end ACSP.Hermitian.Orders
