import ACSP.AffineGroupIntegral
import ACSP.AffineCoordinateAlgebra
import ACSP.RegularKernelEquiv

/-! # Comparing the full congruence kernel of an affine group scheme
with the one in a faithful rational representation -/
namespace ACSP.Arithmetic.Principal
open Levels CategoryTheory ProfiniteGrp.ProfiniteCompletion
noncomputable section
namespace AffineGroup
open WithConv
variable (R : Type) [CommRing R] [HopfAlgebra ℤ R]

def regular : Subalgebra ℚ (Points R ℚ → ℚ) :=
  coordinateAlgebra (fun x a => x.ofConv a)

variable [Algebra.FiniteType ℤ R]
    (s : Finset R) (gen : Algebra.adjoin ℤ (s : Set R) = ⊤)

theorem regular_eq (gen : Algebra.adjoin ℤ (s : Set R) = ⊤) :
    regular R = coordinateAlgebra (model R s gen).coords := by
  let D := coordinateAlgebra (model R s gen).coords
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨a,rfl⟩
    have h : a ∈ Algebra.adjoin ℤ (s : Set R) := by rw [gen]; trivial
    change (fun x : Points R ℚ => x.ofConv a) ∈ D
    induction h using Algebra.adjoin_induction with
    | mem a ha => exact Algebra.subset_adjoin ⟨⟨a,ha⟩,rfl⟩
    | algebraMap z =>
      have eq : (fun x : Points R ℚ => x.ofConv (algebraMap ℤ R z)) =
          algebraMap ℚ (Points R ℚ → ℚ) (z : ℚ) := funext fun x => x.ofConv.commutes z
      rw [eq]
      exact D.algebraMap_mem _
    | add a b _ _ h k =>
      simp only [map_add]
      exact D.add_mem h k
    | mul a b _ _ h k =>
      simp only [map_mul]
      exact D.mul_mem h k
  · apply Algebra.adjoin_le
    rintro _ ⟨a,rfl⟩
    exact Algebra.subset_adjoin ⟨a.val,rfl⟩

variable {G Δ T : Type} [Group G] [Group Δ] [Fintype T] [DecidableEq T]
    {i : Δ →* G} {A : Δ →* Module.End ℤ (T → ℤ)}
    (L : IntegralModel i A) (e : Points R ℚ ≃* G)
    (eq : regular R = coordinateAlgebra (L.coords ∘ e))

include eq in
theorem kernel_equiv :
    Nonempty ((reductions R).projection.ker ≃ₜ* (projection A).ker) := by
  obtain ⟨t,h⟩ := generators R
  have same : coordinateAlgebra (model R t h).coords = coordinateAlgebra (L.transport e).coords :=
    (regular_eq R t h).symm.trans eq
  exact (model R t h).kernel (L.transport e) (expressed_of_le same.ge) (expressed_of_le same.le)

end AffineGroup
end
end ACSP.Arithmetic.Principal
