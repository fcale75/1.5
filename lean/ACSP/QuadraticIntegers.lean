import ACSP.CompactIntegers
import ACSP.ParitySplit

/-!
# The valuation ring in the field obtained by adjoining a square root

Being fixed by every automorphism fixing t means lying in K(t).
Intersect this field with the elements integral over the base ring.
-/
namespace ACSP.LocalHamilton
open TwoLines IntermediateField
noncomputable section

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

theorem simple_fixed (t z : Ω) :
    z ∈ K⟮t⟯ ↔ ∀ g : Gal(Ω/K), g t = t → g z = z := by
  constructor
  · intro hz g gt
    let H := MulAction.stabilizer Gal(Ω/K) t
    have le : K⟮t⟯ ≤ fixedField H :=
      adjoin_simple_le_iff.mpr ((mem_fixedField_iff H t).mpr fun _ h => h)
    exact (mem_fixedField_iff H z).mp (le hz) g gt
  intro h
  rw [← InfiniteGalois.fixedField_fixingSubgroup K⟮t⟯,mem_fixedField_iff]
  intro g hg
  exact h g ((mem_fixingSubgroup_iff _ g).mp hg t (mem_adjoin_simple_self K t))

variable (R K Ω : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [CompactSpace R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω] [Algebra K Ω]
    [Algebra R Ω] [IsScalarTower R K Ω] [IsGalois K Ω] [IsAlgClosed Ω]

theorem root_order (f : ℕ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : IsDomain A)
      (_ : IsDiscreteValuationRing A),
      Nonempty (RootOrder A (AlgEquiv.restrictScalarsHom R (S := K) (A := Ω)) f) := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R Ω (-(2:R)^f)) (by decide : 0 < 2)
  let E := K⟮t⟯
  let _ := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R E Ω := IsScalarTower.of_algebraMap_eq fun a =>
    (IsScalarTower.algebraMap_apply R K Ω a).trans
      (IsScalarTower.algebraMap_apply K E Ω (algebraMap R K a))
  have : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral t)
  let A := integralClosure R E
  let j := (IsScalarTower.toAlgHom R E Ω).comp A.val
  have inj : Function.Injective j := (algebraMap E Ω).injective.comp Subtype.val_injective
  have base : Function.Injective (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R K Ω]
    exact (algebraMap K Ω).injective.comp (IsFractionRing.injective R K)
  refine ⟨A,inferInstance,inferInstance,inferInstance,local_extension R K E,
    ⟨⟨j,inj,base,?_,t,ht,?_⟩⟩⟩
  · intro z hz fixed
    obtain ⟨a,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) z).mpr fixed
    obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hz)
    exact ⟨b,by rw [IsScalarTower.algebraMap_apply R K Ω b,hb]⟩
  intro z
  change (∃ a : A, algebraMap E Ω a.val = z) ↔
    IsIntegral R z ∧ ∀ g : Gal(Ω/K), g t = t → g z = z
  rw [← simple_fixed]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨isIntegral_algebraMap_iff.mpr a.property,a.val.property⟩
  rintro ⟨hz,he⟩
  let a : E := ⟨z,he⟩
  have hint : IsIntegral R a := (isIntegral_algebraMap_iff (B := Ω)).mp hz
  exact ⟨⟨a,hint⟩,rfl⟩

end
end ACSP.LocalHamilton

