import ACSP.SummandPointGroup

/-! # The map from the original power to the quotient on a summand -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory MonObj
noncomputable section
variable {k : Type} [Field k]
    {X Y P Z : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] [GrpObj P] [GrpObj Z]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable (V : Multiplicative B ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))
    (e : B →+ B) (j : X ⟶ Z) (r : Z ⟶ X) [IsMonHom r]
    (split : j ≫ r = 𝟙 X)
    (proj : ∀ z : B, V (.ofAdd z) ≫ r ≫ j = V (.ofAdd (z - e z)))
variable {C : Type} [AddCommGroup C]
    (U : Multiplicative A ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ P))
    (u : Multiplicative C ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    (p : P ⟶ Z) (a : Y ⟶ P) (q : A →+ B)
    (ins : C →+ A) (q' : C →+ e.ker)
    (full : ∀ x, U (.ofAdd x) ≫ p = V (.ofAdd (q x)))
    (pos : ∀ y, u (.ofAdd y) ≫ a = U (.ofAdd (ins y)))
    (eq : ∀ y, (q' y).val = q (ins y))

include split proj full pos eq in
theorem summand_on_points (y : C) :
    u (.ofAdd y) ≫ a ≫ p ≫ r = summandEquiv V e j r split proj (.ofAdd (q' y)) := by
  change _ = V (.ofAdd (q' y).val) ≫ r
  rw [← Category.assoc,pos,← Category.assoc,full,eq]

include split proj full pos eq in
theorem summand_square [IsAlgClosed k] [IsProper Y.hom] [IsProper Z.hom] [IsReduced Y.left] :
    a ≫ p = (a ≫ p ≫ r) ≫ j := by
  apply proper_ext
  intro y
  obtain ⟨x,rfl⟩ := u.surjective y
  have onP := summand_on_points V e j r split proj U u p a q ins q' full pos eq x.toAdd
  change u x ≫ a ≫ p ≫ r = _ at onP
  rw [← Category.assoc (u x) (a ≫ p ≫ r),onP]
  have iden := summandPoints_inclusion V e j r proj (q' x.toAdd)
  rw [eq] at iden
  exact (congrArg (fun t : pt ⟶ P => t ≫ p) (pos x.toAdd)).trans
    (full (ins x.toAdd)) |>.trans iden.symm

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
