import ACSP.RealizedQuotient

/-! # Descent for a summand of a quotient by translations -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory MonObj
noncomputable section
variable {k : Type} [Field k]
    {X Y P Z : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] [GrpObj P] [GrpObj Z]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

theorem translate_natural (b : P ⟶ Y) [IsMonHom b] (x : pt ⟶ P) :
    rightTranslate x ≫ b = b ≫ rightTranslate (x ≫ b) := by
  rw [rightTranslate,rightTranslate,mul_comp,comp_mul,Category.id_comp,Category.comp_id,
    Category.assoc,← Category.assoc b,comp_toBase]

omit [GrpObj X] [GrpObj Z] in
theorem translationQuotient.restrict
    (p : P ⟶ Z) (f : Y ⟶ X) (a : Y ⟶ P) (b : P ⟶ Y) [IsMonHom b] (j : X ⟶ Z)
    (split : a ≫ b = 𝟙 Y) (square : a ≫ p = f ≫ j)
    (U : Multiplicative A ≃* (pt ⟶ P)) (u : Multiplicative B ≃* (pt ⟶ Y))
    {G : AddSubgroup A} {H : AddSubgroup B}
    (proj : ∀ z ∈ G, ∃ y ∈ H, U (.ofAdd z) ≫ b = u (.ofAdd y))
    (quot : translationQuotient p U G) : translationQuotient f u H := by
  intro t ht
  have inv (z : A) (hz : z ∈ G) :
      rightTranslate (U (.ofAdd z)) ≫ b ≫ t ≫ a = b ≫ t ≫ a := by
    obtain ⟨y,hy,eq⟩ := proj z hz
    rw [← Category.assoc,translate_natural,eq,Category.assoc,
      ← Category.assoc (rightTranslate _),ht y hy]
  obtain ⟨r,hr⟩ := quot _ inv
  refine ⟨j ≫ r ≫ b,?_⟩
  rw [← Category.assoc,← square,Category.assoc,← Category.assoc p,hr]
  simp only [← Category.assoc,split,Category.id_comp]
  rw [Category.assoc,split,Category.comp_id]

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
