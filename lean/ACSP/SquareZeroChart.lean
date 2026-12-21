import ACSP.SquareZeroTriples
import ACSP.DeckGroupScheme

/-! # A common affine neighbourhood for points reducing to the identity -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k A R : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (I : Ideal A)
set_option maxHeartbeats 1800000
local notation "S" => Spec (CommRingCat.of k)
variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

theorem onto_spec (h : R →ₐ[k] A) (onto : Function.Surjective h)
    (sq : ∀ z, h z = 0 → z^2 = 0) : Function.Surjective (change h).left := by
  change Function.Surjective (PrimeSpectrum.comap h.toRingHom)
  rw [← Set.range_eq_univ,range_comap_of_surjective _ _ onto]
  refine Set.eq_univ_of_forall fun x => (PrimeSpectrum.mem_zeroLocus _ _).mpr ?_
  intro z hz
  apply x.isPrime.mem_of_pow_mem 2
  rw [sq z hz]
  exact x.asIdeal.zero_mem

theorem onto_reduction (k : Type) [Field k] {A : Type} [CommRing A] [Algebra k A]
    (I : Ideal A) (sq : I^2 = ⊥) :
    Function.Surjective (change (Ideal.Quotient.mkₐ k I)).left := by
  apply onto_spec _ Ideal.Quotient.mk_surjective
  intro z hz
  have h := Ideal.Quotient.eq_zero_iff_mem.mp hz
  rw [pow_two]
  exact product_zero I sq h h

theorem identity_chart (G : Over (Spec (CommRingCat.of k))) [GrpObj G] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (j : base k R ⟶ G),
      IsOpenImmersion j.left ∧
        Set.range (1 : Over.mk (𝟙 S) ⟶ G).left ⊆ Set.range j.left := by
  let u := (1 : Over.mk (𝟙 S) ⟶ G).left
  let x := IsLocalRing.closedPoint k
  let W := G.left.affineCover
  let i := W.idx (u x)
  let U := Over.mk (W.f i ≫ G.hom)
  let a : U ⟶ G := Over.homMk (W.f i) rfl
  have aff : IsAffine U.left := inferInstanceAs (IsAffine (G.left.affineCover.X i))
  obtain ⟨B,⟨e⟩⟩ := (essImage_algSpec (G := U)).mpr aff
  have iso : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  refine ⟨B.unop,inferInstance,inferInstance,e.hom ≫ a,?_,?_⟩
  · change IsOpenImmersion (e.hom.left ≫ G.left.affineCover.f i)
    infer_instance
  · rintro _ ⟨y,rfl⟩
    obtain ⟨v,hv⟩ := W.covers (u x)
    refine ⟨e.inv.left v,?_⟩
    have h : e.inv.left ≫ e.hom.left = 𝟙 _ := by rw [← Over.comp_left,e.inv_hom_id]; rfl
    change (e.hom.left ≫ W.f i) (e.inv.left v) = u y
    rw [Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply e.inv.left e.hom.left,h,Subsingleton.elim (α := PrimeSpectrum k) y x]
    exact hv

end
end ACSP.Inversion.SquareZero
