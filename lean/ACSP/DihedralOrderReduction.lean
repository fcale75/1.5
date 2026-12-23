import ACSP.DihedralOrderDivisible

/-! # The integral splitting of a maximal order from a stable basis -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {p : ℕ} [Fact p.Prime]

variable (S : StarSubalgebra ℤ D) (f : D →+* Matrix (Fin 2) (Fin 2) ℚ_[p])

omit [Algebra ℚ D] in
theorem restricted_matrix :
    (∀ x ∈ S, ∃ M, scalarMatrix p M = f x) →
    ∃ r : S →+* Matrix (Fin 2) (Fin 2) ℤ_[p], ∀ x, scalarMatrix p (r x) = f x := by
  intro h
  choose m hm using fun x : S => h x x.property
  have inj := scalarMatrix_injective (p := p)
  exact ⟨{
    toFun := m
    map_zero' := inj (by rw [hm,map_zero]; exact map_zero f)
    map_one' := inj (by rw [hm,map_one]; exact map_one f)
    map_add' := fun x y => inj (by rw [hm,map_add,hm,hm]; exact map_add f x.val y.val)
    map_mul' := fun x y => inj (by rw [hm,map_mul,hm,hm]; exact map_mul f x.val y.val) },hm⟩

namespace AuxiliaryOrder
variable {r : ℕ} (A : AuxiliaryOrder D r) [Fact A.p.Prime] (B : QuaternionModel ℚ D)

include B in
theorem integral_of_stable (φ : D →+* Matrix (Fin 2) (Fin 2) ℚ_[A.p])
    (adj : ∀ x, φ (star x) = (φ x).adjugate)
    (stable : ∀ x ∈ A.S, ∃ M, scalarMatrix A.p M = φ x) :
    ∃ T : IntegralSplit A, ∀ x : A.S, scalarMatrix A.p (T.matrix x) = φ x := by
  obtain ⟨m,hm⟩ := restricted_matrix A.S φ stable
  have ker (x : A.S) (h : PadicInt.toZMod.mapMatrix (m x) = 0) :
      ∃ y : A.S, x = A.p • y := by
    obtain ⟨y,hy,e⟩ := order_divisible B A.S.toSubalgebra φ adj stable A.maximal
      x x.property (m x) (hm x) h
    exact ⟨⟨y,hy⟩,Subtype.ext e⟩
  obtain ⟨b⟩ := order_basis B A.S.toSubalgebra A.maximal.1
  refine ⟨⟨m,?_,reduction_surjective b (PadicInt.toZMod.mapMatrix.comp m).toAddMonoidHom ker,ker⟩,hm⟩
  intro x
  apply scalarMatrix_injective
  rw [hm]
  change φ (star (x : D)) = _
  rw [adj,← hm]
  exact (RingHom.map_adjugate (algebraMap ℤ_[A.p] ℚ_[A.p]) (m x)).symm

end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
