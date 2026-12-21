import ACSP.ThetaOrbit
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counting translates of the fixed space

Each translate is a simultaneous eigenspace or a subspace of one.
Distinct weights make the sum of these copies direct, even when
the ambient representation is infinite dimensional.
-/
namespace ACSP.Theta
open Module
noncomputable section
variable {k Z ι L : Type} [Field k] [AddCommGroup Z] [Module k Z] [Fintype ι]
    {U V : Submodule k Z} [FiniteDimensional k V]

theorem multiplicity (le : U ≤ V) (A : L → Module.End k Z)
    (comm : ∀ x y, Commute (A x) (A y))
    (w : ι → L → k) (sep : Function.Injective w)
    (B : ι → Z ≃ₗ[k] Z) (maps : ∀ i z, z ∈ U → B i z ∈ V)
    (eigen : ∀ i z, z ∈ U → ∀ l, A l (B i z) = w i l • B i z) :
    Fintype.card ι * finrank k U ≤ finrank k V := by
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le le
  let p (i : ι) : Submodule k Z := ⨅ l, (A l).maxGenEigenspace (w i l)
  have indep : iSupIndep p :=
    (Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo A
      (fun l t => Module.End.mapsTo_maxGenEigenspace_of_comm (comm t l))).comp sep
  have mem (i : ι) (z : U) : B i z.val ∈ p i := by
    apply (Submodule.mem_iInf _).mpr
    intro l
    apply (Module.End.mem_maxGenEigenspace _ _ _).mpr
    refine ⟨1,?_⟩
    rw [pow_one,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,sub_eq_zero]
    exact eigen _ _ z.property _
  let f : (ι → U) →ₗ[k] Z :=
    { toFun z := ∑ i, B i (z i).val
      map_add' x y := by simp [Finset.sum_add_distrib]
      map_smul' c x := by simp [Finset.smul_sum] }
  let t := f.codRestrict V fun z => V.sum_mem fun i _ => maps _ _ (z i).property
  have inj : Function.Injective t := by
    intro x y eq
    have h := (iSupIndep_iff_finsetSum_eq_imp_eq p).mp indep Finset.univ
      (fun i => B i (x i).val) (fun i => B i (y i).val)
      (fun i _ => ⟨mem i _,mem i _⟩) (congrArg Subtype.val eq)
    exact funext fun i => Subtype.ext ((B i).injective (h i (Finset.mem_univ _)))
  simpa only [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
    LinearMap.finrank_le_finrank_of_injective inj

end
end ACSP.Theta
