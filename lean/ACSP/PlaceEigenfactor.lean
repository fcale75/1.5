import ACSP.PlaceQuotientFactor

/-! # A local tensor factor retaining the eigenvalues of a chosen vector -/
namespace ACSP.LocalGroups.Place
open Filter Topology Weil Detection Picard ClassSet
noncomputable section
variable {ι G K X : Type} [Group G] [TopologicalSpace G] [Field K] [CharZero K]
    [IsAlgClosed K] [AddCommGroup X] [Module K X] {L : LocalGroups ι}
    (v : Place L G) (π : L.H →* X ≃ₗ[K] X)

theorem eigenfactor (sm : Smooth π) (ad : Admissible π)
    (irr : ∀ Z, Stable π Z → Z ≠ ⊥ → Z = ⊤) {x : X} (nx : x ≠ 0) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : Nontrivial W)
      (τ : G →* W ≃ₗ[K] W), Smooth τ ∧ Admissible τ ∧
      (∀ T, Stable τ T → T ≠ ⊥ → T = ⊤) ∧ IsTensorFactor v.factor π τ ∧
        ∃ w : W, w ≠ 0 ∧ ∀ g (a : K), π (v.factor.incl g) x = a • x → τ g w = a • w := by
  obtain ⟨Q⟩ := exists_simple (π.comp v.factor.incl) x nx
  obtain ⟨s,d,t⟩ := v.local_quotient π sm ad irr nx Q
  let w := Q.N.mkQ (generator (π.comp v.factor.incl) x)
  have n : w ≠ 0 := Q.nz
  refine ⟨_,_,_,⟨w,0,n⟩,Q.σ,s,d,Q.irreducible,t,w,n,?_⟩
  intro g a h
  unfold w
  rw [Q.act,← map_smul]
  exact congrArg Q.N.mkQ (Subtype.ext h)

end
end ACSP.LocalGroups.Place
