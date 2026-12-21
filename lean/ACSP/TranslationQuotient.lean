import ACSP.ProperPointMaps

/-! # The map back from a quotient by a finite group of translations -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory MonObj
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [IsProper Y.hom]
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable [GrpObj Y] [GrpObj X] [IsCommMonObj Y]
    {A : Type} [AddCommGroup A]
    (f : Y ⟶ X) [IsMonHom f]
    (u : Multiplicative A ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))

/-- The factorization property of the quotient by translations.
Only maps to the original group scheme are needed. -/
def translationQuotient (G : AddSubgroup A) : Prop :=
  ∀ a : Y ⟶ Y, (∀ z ∈ G, rightTranslate (u (.ofAdd z)) ≫ a = a) →
    ∃ g : X ⟶ Y, f ≫ g = a

omit [IsProper X.hom] [GrpObj X] in
theorem quotient_return [IsReduced Y.left] {G : AddSubgroup A} {n : ℕ}
    (quot : translationQuotient f u G) (kill : ∀ z ∈ G, n • z = 0) :
    ∃ g : X ⟶ Y, f ≫ g = (𝟙 Y)^n := by
  apply quot
  intro z hz
  have zero : (u (.ofAdd z))^n = 1 := by
    rw [← map_pow]
    exact (congrArg u (congrArg Multiplicative.ofAdd (kill z hz))).trans (map_one u)
  apply proper_ext
  intro x
  rw [← Category.assoc,translate_point,comp_pow,comp_pow,Category.comp_id,Category.comp_id,
    mul_pow,zero,_root_.mul_one]

omit [IsCommMonObj Y] [IsProper Y.hom] in
theorem quotient_second [IsReduced X.left] (g : X ⟶ Y) {n : ℕ}
    (eq : f ≫ g = (𝟙 Y)^n) (onto : Function.Surjective (onPoints f)) :
    g ≫ f = (𝟙 X)^n := by
  apply proper_ext
  intro x
  obtain ⟨y,rfl⟩ := onto x
  change (y ≫ f) ≫ g ≫ f = (y ≫ f) ≫ (𝟙 X)^n
  rw [Category.assoc,← Category.assoc f,eq,pow_comp,Category.id_comp,
    comp_pow,comp_pow,Category.comp_id]

theorem quotient_isogeny [IsReduced Y.left] [IsReduced X.left]
    {G : AddSubgroup A} {n : ℕ} (quot : translationQuotient f u G)
    (kill : ∀ z ∈ G, n • z = 0) (onto : Function.Surjective (onPoints f))
    (source : Etale ((𝟙 Y)^n).left) (target : Etale ((𝟙 X)^n).left) :
    IsFinite f.left ∧ Etale f.left ∧ Surjective f.left := by
  obtain ⟨g,eq⟩ := quotient_return f u quot kill
  have other := quotient_second f g eq onto
  obtain ⟨fin,et⟩ := finite_etale_of_composites f g (by rwa [eq]) (by rwa [other])
  exact ⟨fin,et,proper_surjective f onto⟩

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
