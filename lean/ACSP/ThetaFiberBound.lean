import ACSP.ThetaFiberPoints

/-! # Bounding the length over a local base by the dimension of the closed fiber -/
namespace ACSP.Inversion
open Module IsLocalRing
noncomputable section
variable {k R S : Type} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    [FiniteDimensional k R] [CommRing S] [Algebra k S] [FiniteDimensional k S]
variable [IsLocalRing R] [Algebra R S] [IsScalarTower k R S]
local notation "m" => maximalIdeal R
local notation "I" => Ideal.map (algebraMap R S) (maximalIdeal R)


omit [IsAlgClosed k] in
theorem fiber_bound :
    finrank k S ≤ finrank k (S ⧸ I) * finrank k R := by
  have : Module.Finite R S := Module.Finite.of_restrictScalars_finite k R S
  let b := Module.finBasis k (S ⧸ I)
  choose a ha using fun i => Ideal.Quotient.mk_surjective (b i)
  have full : Submodule.span R (Set.range a) = ⊤ := by
    apply (quotient_span_eq_top_iff_span_eq_top _).mp
    have eq : Ideal.Quotient.mk I ∘ a = b := funext ha
    rw [← Set.range_comp,eq]
    have full : Submodule.span R (Set.range b) = ⊤ :=
      (Submodule.restrictScalars_eq_top_iff k R (S ⧸ I)).mp
        (top_unique (b.span_eq.ge.trans (Submodule.span_le_restrictScalars k R _)))
    apply (Submodule.restrictScalars_eq_top_iff R (R ⧸ m) (S ⧸ I)).mp
    exact top_unique (full.ge.trans (Submodule.span_le_restrictScalars R _ _))
  let f := Finsupp.linearCombination R a
  have onto : Function.Surjective f :=
    LinearMap.range_eq_top.mp ((Finsupp.range_linearCombination R).trans full)
  have h := LinearMap.finrank_le_finrank_of_surjective (f := f.restrictScalars k) onto
  rwa [finrank_finsupp,Fintype.card_fin] at h

theorem unramified_bound [Algebra.FormallyUnramified R S] [Finite (S →ₐ[k] k)] :
    finrank k S ≤ Nat.card (S →ₐ[k] k) * finrank k R := by
  have : Module.Finite R S := Module.Finite.of_restrictScalars_finite k R S
  have : IsReduced (S ⧸ I) := (Ideal.isRadical_iff_quotient_reduced _).mp
    (Algebra.FormallyUnramified.isRadical_map_isMaximal R S m)
  let j := fun x : (S ⧸ I) →ₐ[k] k => x.comp (Ideal.Quotient.mkₐ k I)
  have inj : Function.Injective j := by
    intro x y h
    apply AlgHom.ext
    intro z
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mkₐ_surjective k I z
    exact DFunLike.congr_fun h w
  have : Finite ((S ⧸ I) →ₐ[k] k) := Finite.of_injective _ inj
  exact (fiber_bound (R := R) (k := k) (S := S)).trans
    (Nat.mul_le_mul_right _ (reduced_rank.trans (Nat.card_le_card_of_injective j inj)))

end
end ACSP.Inversion
