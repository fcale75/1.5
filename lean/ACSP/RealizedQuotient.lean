import ACSP.TranslationQuotient

/-! # Comparing the quotient map with its description on points -/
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

variable {B : Type} [AddCommGroup B]
    (v : Multiplicative B ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (q : A →+ B)
    (points : ∀ x : A, u (.ofAdd x) ≫ f = v (.ofAdd (q x)))

omit [IsProper X.hom] [IsProper Y.hom] [IsCommMonObj Y] [IsAlgClosed k] in
include points in
theorem points_kernel : pointKernel f u = q.ker := by
  ext x
  change (u (.ofAdd x) ≫ f = 1) ↔ q x = 0
  rw [points,← map_one v,v.injective.eq_iff]
  exact Multiplicative.ofAdd.injective.eq_iff

omit [IsProper X.hom] [IsProper Y.hom] [IsCommMonObj Y] [IsAlgClosed k] in
include points in
theorem points_surjective (onto : Function.Surjective q) : Function.Surjective (onPoints f) := by
  intro y
  obtain ⟨b,rfl⟩ := v.surjective y
  obtain ⟨x,hx⟩ := onto b.toAdd
  exact ⟨u (.ofAdd x),(points x).trans (by rw [hx]; rfl)⟩

def oddEtale (Z : Over (Spec (CommRingCat.of k))) [GrpObj Z] : Prop :=
  ∀ n : ℕ, Odd n → Etale ((𝟙 Z)^n).left

include points in
theorem realized_quotient [IsReduced Y.left] [IsReduced X.left]
    (quot : translationQuotient f u q.ker) (onto : Function.Surjective q)
    {n : ℕ} (odd : Odd n) (kill : ∀ z, q z = 0 → n • z = 0)
    (source : oddEtale Y) (target : oddEtale X) :
    IsFinite f.left ∧ Etale f.left ∧ Surjective f.left :=
  quotient_isogeny f u quot (n := n) kill (points_surjective f u v q points onto)
    (source n odd) (target n odd)

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
