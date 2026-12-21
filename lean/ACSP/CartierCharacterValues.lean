import ACSP.CartierDualPointTest

/-! # Comparing characters with values on variable test algebras -/
namespace ACSP.Inversion.Cartier
open TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap)
noncomputable section
variable {k R A B : Type} [Field k] [CommRing R] [Algebra k R]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (z : R ⊗[k] R)

theorem evaluate_character (x : R →ₐ[k] A) (i : A →ₐ[k] B) (g : R →ₐ[k] B) :
    productMap i g (character z x) = productMap (i.comp x) g z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [character,Algebra.TensorProduct.productMap_apply_tmul,AlgHom.comp_apply,
      map_mul,Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.includeRight_apply,
      map_one,mul_one,one_mul]
  | add a b ha hb =>
    unfold character at *
    rw [map_add,map_add,map_add,ha,hb]

/-- Distinct points give distinct characters as morphisms of group schemes. -/
def distinctCharacters : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra k S] (x y : R →ₐ[k] S),
    (∀ (T : Type) [CommRing T] [Algebra k T] (i : S →ₐ[k] T) (g : R →ₐ[k] T),
      productMap (i.comp x) g z = productMap (i.comp y) g z) → x = y

theorem distinctCharacters.injective (h : distinctCharacters z) :
    Function.Injective (character z (A := A)) := by
  intro x y e
  apply h A x y
  intro T _ _ i g
  rw [← evaluate_character,← evaluate_character,e]

end
end ACSP.Inversion.Cartier
