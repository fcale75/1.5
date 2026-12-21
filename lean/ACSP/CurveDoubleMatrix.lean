import ACSP.CurvePairTraces

/-! # The matrix of twice a polarization from its restrictions to curves -/
namespace ACSP.Inversion.HamiltonCurve.Omega
open scoped Classical Quaternion
open ACSP.Arithmetic.HamiltonSplit.TateQuotient
noncomputable section
variable {k J : Type} [Field k] [CharP k 2] [DecidableEq J] (w : Omega k)
local notation "Y" => Points k
local notation "R" => AddMonoid.End (Points k)
local notation "V" => J → Points k
variable (F : AddMonoid.End (J → Points k))

def component (i j : J) : R where
  toFun x := F (Pi.single j x) i
  map_zero' := by simp
  map_add' x y := by rw [Pi.single_add,map_add,Pi.add_apply]

def integerTraces : Prop :=
  ∀ i j : J, ∀ g : ℍ[ℤ], basisTest g → ∃ n : ℤ,
    component F i j * w.integral g + w.integral (star g) * component F j i = n

variable [Fintype J] [IsAlgClosed k]

theorem double_matrix (t : integerTraces w F) :
    ∃ a : Matrix J J ℍ[ℤ], star a = a ∧ ∀ x, w.powerAction J a x = F x + F x := by
  choose u hu hv using fun i j => double_pair w.basis
    (component F i j) (component F j i) (t i j)
  refine ⟨Matrix.of u,Matrix.ext fun i j => ?_,fun x => ?_⟩
  · change star (u j i) = u i j
    apply sub_eq_zero.mp
    apply faithful_integral w
    rw [map_sub,sub_eq_zero]
    exact (hv j i).trans (hu i j).symm
  have decomp : ∑ j : J, Pi.single j (x j) = x := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i,Pi.single_eq_same]
    · intro j _ ne
      exact Pi.single_eq_of_ne ne.symm _
    simp
  funext i
  change (∑ j, w.basis.liftHom (u i j) (x j)) = F x i + F x i
  simp only [hu]
  change (∑ j, (component F i j (x j) + component F i j (x j))) = _
  rw [Finset.sum_add_distrib]
  have sum : ∑ j, component F i j (x j) = F x i := by
    change ∑ j, F (Pi.single j (x j)) i = _
    rw [← Finset.sum_apply,← map_sum,decomp]
  rw [sum]

end
end ACSP.Inversion.HamiltonCurve.Omega
