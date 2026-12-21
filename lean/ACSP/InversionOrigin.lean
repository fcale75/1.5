import ACSP.InversionLocalSquare
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! # Prescribing the affine neighborhood of the rational origin -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {L M : X.Modules} {U : X.Opens}
    {α : L ⟶ (Scheme.Modules.pushforward s).obj L}
    {η : M ⟶ (Scheme.Modules.pushforward s).obj M}
    {inv : s ≫ s = 𝟙 X}

variable (e : Spec (CommRingCat.of k) ⟶ X)

def origin : X := e (IsLocalRing.closedPoint k)

theorem range_origin : Set.range e = {origin e} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact congrArg e (Subsingleton.elim z (IsLocalRing.closedPoint k))
  · rintro rfl
    exact Set.mem_range_self _

theorem fixed_origin (fix : e ≫ s = e) : s (origin e) = origin e := by
  exact congrArg (fun f : Spec (CommRingCat.of k) ⟶ X => f (IsLocalRing.closedPoint k)) fix

theorem closed_origin [X.IsSeparated] (rat : e ≫ p = 𝟙 _) :
    IsClosed ({origin e} : Set X) := by
  have : IsClosedImmersion (e ≫ p) := by rw [rat]; infer_instance
  have := IsClosedImmersion.of_comp e p
  rw [← range_origin]
  exact e.isClosedEmbedding.isClosed_range

theorem affine_origin (aff : IsAffineOpen U) (inside : origin e ∈ U) :
    ∃ z : Spec (CommRingCat.of k) ⟶ Spec Γ(X,U), z ≫ aff.fromSpec = e := by
  have sub : Set.range e ⊆ Set.range aff.fromSpec := by
    rw [range_origin,aff.range_fromSpec]
    exact Set.singleton_subset_iff.mpr inside
  exact ⟨_,IsOpenImmersion.lift_fac _ _ sub⟩

variable {Λ A₀ : Type} [CommRing A₀] [SetLike Λ A₀] [AddSubgroupClass Λ A₀]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜] (j : X ⟶ Proj 𝒜) [IsClosedImmersion j]

include j in
theorem separated : X.IsSeparated := by
  rw [Scheme.isSeparated_iff,← terminal.comp_from j]
  infer_instance

include j in
theorem prescribed [CompactSpace X] (inv : s ≫ s = 𝟙 X) (rat : e ≫ p = 𝟙 _) (fix : e ≫ s = e)
    (T : LocalSquare α η U) (inside : origin e ∈ U) :
    ∃ D : Atlas X s (origin e), D.U (origin e) = U := by
  classical
  have := separated j
  obtain ⟨D,le⟩ := atlas j inv (closed_origin e rat) (fixed_origin e fix) inside
  let V (x : X) := if x = origin e then U else D.U x
  have bigger (x : X) : D.U x ≤ V x := by
    unfold V
    split
    · subst x; exact le
    · exact le_rfl
  refine ⟨⟨V,D.I,D.origin,?_,?_,?_,?_⟩,ite_eq_left rfl⟩
  · intro x
    obtain ⟨i,hi,h⟩ := D.covers x
    exact ⟨i,hi,bigger i h⟩
  · intro i
    unfold V
    split
    · exact T.affine
    · exact D.affine i
  · intro i z
    unfold V
    split
    · exact stable_iff inv T z
    · exact D.stable i z
  · intro i
    unfold V
    split
    · exact iff_of_true inside (by assumption)
    · exact D.unique i

end
end ACSP.Inversion.ProjectivePair.Cech
