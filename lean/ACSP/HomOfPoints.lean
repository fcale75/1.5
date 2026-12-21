import ACSP.CommutativePoints

/-! # Detecting a homomorphism of group schemes on rational points -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory CartesianMonoidalCategory
open ProjectivePair.Cech.LocalFrameMap
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [IsReduced X.left] [IsProper Y.hom]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

set_option backward.isDefEq.respectTransparency false in
theorem hom_of_points (f : X ⟶ Y)
    (h : ∀ x y : pt ⟶ X, (x * y) ≫ f = (x ≫ f) * (y ≫ f)) : IsMonHom f := by
  have : IsReduced (X ⊗ X).left := reduced_product X.hom X.hom
  have : IsProper (X ⊗ X).hom := by
    change IsProper (Limits.pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  constructor
  · rw [one_eq_one,one_eq_one]
    have e := h 1 1
    rw [_root_.one_mul] at e
    exact mul_left_cancel (e.symm.trans (_root_.mul_one _).symm)
  · rw [mul_eq_mul,mul_eq_mul,comp_mul]
    apply proper_ext
    intro x
    rw [← Category.assoc,comp_mul,comp_mul,h]
    simp

theorem hom_of_labels {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (u : Multiplicative A ≃* (pt ⟶ X)) (v : Multiplicative B ≃* (pt ⟶ Y))
    (f : X ⟶ Y) (g : A →+ B)
    (act : ∀ x, u (.ofAdd x) ≫ f = v (.ofAdd (g x))) : IsMonHom f := by
  apply hom_of_points
  intro x y
  obtain ⟨a,rfl⟩ := u.surjective x
  obtain ⟨b,rfl⟩ := u.surjective y
  rw [← map_mul u]
  change u (.ofAdd (a.toAdd + b.toAdd)) ≫ f =
    (u (.ofAdd a.toAdd) ≫ f) * (u (.ofAdd b.toAdd) ≫ f)
  rw [act,act,act,map_add,ofAdd_add,map_mul]

end
end ACSP.Inversion.SquareZero
