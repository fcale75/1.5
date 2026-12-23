import PowerIndex
import SquareDegree

/-! # Products of copies of a fixed proper group

A chosen product presentation need not preserve origins. Translating each
projection gives a new product presentation by homomorphisms.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj MonoidalCategory
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open FiniteDegree
noncomputable section
set_option maxHeartbeats 2700000
variable {k J : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X E : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj E]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    (p : J → (X ⟶ E)) (lim : IsLimit (Fan.mk (f := fun _ : J => E) X p))
local notation "x" => (CartesianMonoidalCategory.fst X X : X ⊗ X ⟶ X)
local notation "y" => (CartesianMonoidalCategory.snd X X : X ⊗ X ⟶ X)

omit [CharP k 2] [IsAlgClosed k] [GrpObj X] [GrpObj E] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left] in
lemma fan_proj {Z : Over (Spec (CommRingCat.of k))}
    (l : IsLimit (Fan.mk (f := fun _ : J => E) X p)) (f : J → (Z ⟶ E)) (j : J) :
    Fan.IsLimit.lift l f ≫ p j = f j := Fan.IsLimit.fac l f j

include lim in
omit [AlgebraicGeometry.IsIntegral E.left] in
theorem translate_projections :
    ∃ q : J → (X ⟶ E), (∀ j, IsMonHom (q j)) ∧ Nonempty (IsLimit (Fan.mk (f := fun _ : J => E) X q)) := by
  choose q hq t eq using fun j => translate_hom (p j)
  refine ⟨q,hq,⟨Fan.IsLimit.mk _
    (fun s => Fan.IsLimit.lift lim (fun j => s.proj j ≫ rightTranslate (t j))) ?_ ?_⟩⟩
  · intro s j
    have i : IsIso (rightTranslate (t j)) := by
      refine ⟨rightTranslate (t j)⁻¹,?_,?_⟩
      · rw [← translate_mul,mul_inv_cancel,translate_one]
      · rw [← translate_mul,inv_mul_cancel,translate_one]
    apply (cancel_mono (rightTranslate (t j))).mp
    change (Fan.IsLimit.lift lim _ ≫ q j) ≫ _ = _
    rw [Category.assoc,← eq,fan_proj p]
  · intro s m hm
    apply Fan.IsLimit.hom_ext lim
    intro j
    change m ≫ p j = Fan.IsLimit.lift lim _ ≫ p j
    rw [fan_proj p,eq,← Category.assoc]
    exact congrArg (· ≫ rightTranslate (t j)) (hm j)

def doubled (i : J ⊕ J) : X ⊗ X ⟶ E :=
  Sum.elim (fun j => x ≫ p j) (fun j => y ≫ p j) i

def double_fan (l : IsLimit (Fan.mk (f := fun _ : J => E) X p)) : IsLimit (Fan.mk (f := fun _ : J ⊕ J => E) (X ⊗ X) (doubled p)) := by
  refine Fan.IsLimit.mk _ (fun s => CartesianMonoidalCategory.lift
    (Fan.IsLimit.lift l (fun j => s.proj (.inl j)))
    (Fan.IsLimit.lift l (fun j => s.proj (.inr j)))) ?_ ?_
  · intro s i
    cases i <;> simp [doubled,fan_proj p]
  · intro s m hm
    apply CartesianMonoidalCategory.hom_ext <;> apply Fan.IsLimit.hom_ext l
    · intro j
      simpa [doubled,fan_proj p] using hm (.inl j)
    · intro j
      simpa [doubled,fan_proj p] using hm (.inr j)

include lim in
omit [CharP k 2] in
theorem fan_dilation [Fintype J] [∀ j, IsMonHom (p j)] [IsCommMonObj E]
    (deg : dilation E) : dilation X := by
  intro n hn
  have := power_hom (X := E) n
  have dim : numericalDimension X = Fintype.card J * numericalDimension E :=
    group_power_dimension E p lim
  rw [diagonal_degree p lim (fun _ => (𝟙 E)^n) _ (by
    intro j
    rw [pow_comp,comp_pow,Category.id_comp,Category.comp_id]),Finset.prod_const,
    Finset.card_univ,deg n hn,dim]
  simp only [← pow_mul]
  congr 1
  ring

end
end ACSP.Polarization.Snapper
