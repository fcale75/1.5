import ACSP.CurveDoubleMatrix

/-! # The two matrices of a family on the square of the elliptic power -/
namespace ACSP.Inversion.HamiltonCurve.Omega
open scoped Classical Quaternion
open ACSP.Arithmetic.HamiltonSplit.TateQuotient
noncomputable section
variable {k J : Type} [Field k] [CharP k 2] [DecidableEq J] (w : Omega k)
local notation "Y" => Points k
local notation "R" => AddMonoid.End (Points k)
local notation "V" => J → Points k
variable (F : AddMonoid.End (J → Points k))

variable (G : AddMonoid.End (J → Points k))

def oppositeTraces : Prop :=
  ∀ i j : J, ∀ g : ℍ[ℤ], basisTest g → ∃ n : ℤ,
    component F i j * w.integral g + w.integral (star g) * component G j i = n

variable [Fintype J]

theorem double_components (a : Matrix J J ℍ[ℤ])
    (hu : ∀ i j, w.basis.liftHom (a i j) = component F i j + component F i j)
    (x : J → Points k) : w.powerAction J a x = F x + F x := by
  have decomp : ∑ j : J, Pi.single j (x j) = x := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i,Pi.single_eq_same]
    · intro j _ ne
      exact Pi.single_eq_of_ne ne.symm _
    simp
  funext i
  change (∑ j, w.basis.liftHom (a i j) (x j)) = F x i + F x i
  simp only [hu]
  change (∑ j, (component F i j (x j) + component F i j (x j))) = _
  rw [Finset.sum_add_distrib]
  have sum : ∑ j, component F i j (x j) = F x i := by
    change ∑ j, F (Pi.single j (x j)) i = _
    rw [← Finset.sum_apply,← map_sum,decomp]
  rw [sum]

theorem opposite_matrices (t : oppositeTraces w F G) :
    ∃ a : Matrix J J ℍ[ℤ], (∀ x, w.powerAction J a x = F x + F x) ∧
      ∀ x, w.powerAction J (star a) x = G x + G x := by
  choose u hu hv using fun i j => double_pair w.basis
    (component F i j) (component G j i) (t i j)
  exact ⟨Matrix.of u,w.double_components F _ hu,w.double_components G _ (fun i j => hv j i)⟩

end
end ACSP.Inversion.HamiltonCurve.Omega
