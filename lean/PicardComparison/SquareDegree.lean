import CrossDegree
import ACSP.DiagonalDegreeLaw
import ACSP.GroupPowerDimension

/-! # Degrees on the square, including nonfinite endomorphisms -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
noncomputable section
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem (X ⊗ X).left B) (S : PicardProducts X)
local notation "x" => (CartesianMonoidalCategory.fst X X : X ⊗ X ⟶ X)
local notation "y" => (CartesianMonoidalCategory.snd X X : X ⊗ X ⟶ X)
attribute [local instance] PicardProducts.c PicardProducts.a

open FiniteDegree
omit [GrpObj X] [IsCommMonObj X] [IsAlgClosed k] [CharP k 2] [IsProper X.hom]
  [AlgebraicGeometry.IsIntegral X.left] in
theorem square_fan :
    Nonempty (IsLimit (Fan.mk (f := fun _ : Bool => X) (X ⊗ X) (fun b => if b then x else y))) := by
  refine ⟨Fan.IsLimit.mk _ (fun s => CartesianMonoidalCategory.lift (s.proj true) (s.proj false)) ?_ ?_⟩
  · intro s j
    cases j <;> simp
  · intro s m hm
    apply CartesianMonoidalCategory.hom_ext
    · simpa using hm true
    · simpa using hm false

omit [CharP k 2] in
theorem second_degree (g : X ⟶ X) [IsMonHom g] :
    degree (secondMap g).left = degree g.left := by
  have : IsProper (X ⊗ X).hom := by rw [Over.tensorObj_hom]; infer_instance
  have := integral_square (X := X)
  let p : Bool → (X ⊗ X ⟶ X) := fun b => if b then x else y
  let v : Bool → (X ⟶ X) := fun b => if b then 𝟙 X else g
  have : ∀ b, IsMonHom (v b) := by
    intro b
    cases b
    · exact inferInstanceAs (IsMonHom g)
    · exact inferInstanceAs (IsMonHom (𝟙 X))
  rw [diagonal_degree p (square_fan (X := X)).some v (secondMap g)
    (by intro b; cases b <;> simp [p,v,secondMap])]
  simp [v,Over.id_left,degree_iso]

omit [CharP k 2] in
theorem square_dilation (d : dilation X) : dilation (X ⊗ X) := by
  have : IsProper (X ⊗ X).hom := by rw [Over.tensorObj_hom]; infer_instance
  have := integral_square (X := X)
  let p : Bool → (X ⊗ X ⟶ X) := fun b => if b then x else y
  let lim := (square_fan (X := X)).some
  have dim : numericalDimension (X ⊗ X) = 2 * numericalDimension X := by
    simpa only [Fintype.card_bool,numericalDimension] using group_power_dimension X p lim
  intro n hn
  have := power_hom (X := X) n
  have hp (b : Bool) : IsMonHom (p b) := by
    cases b <;> simp only [p,Bool.false_eq_true,↓reduceIte] <;> infer_instance
  rw [diagonal_degree p lim (fun _ => (𝟙 X)^n) _ (by
    intro b
    have := hp b
    rw [pow_comp,comp_pow,Category.id_comp,Category.comp_id]),Finset.prod_const,
    Finset.card_univ,Fintype.card_bool,d n hn,dim,Nat.mul_comm 2, pow_mul]

end
end ACSP.Polarization.Snapper
