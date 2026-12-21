import ACSP.ThetaDualVariation

/-! # Testing a pairing on a connected finite kernel over just the dual numbers -/
namespace ACSP.Inversion.Cartier
open Module TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap)
noncomputable section

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    (z : R ⊗[k] R) {A : Type} [CommRing A] [Algebra k A]

/-- The character of the second variable obtained by fixing the first point. -/
def character (x : R →ₐ[k] A) : A ⊗[k] R :=
  productMap ((includeLeft : A →ₐ[k] A ⊗[k] R).comp x) includeRight z

theorem coefficient (x : R →ₐ[k] A) (f : R →ₗ[k] k) :
    (TensorProduct.rid k A) (f.lTensor A (character z x)) = x (second f z) := by
  unfold character
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.productMap_apply_tmul,AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul,second_tmul,map_smul]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,map_add,map_add]

theorem derivative (p : R →ₐ[k] k)
    (sep : Function.Injective (character z (A := DualNumber k)))
    (f : R →ₗ[k] k) (df : ∀ x y, f (x*y) = p x * f y + p y * f x)
    (zero : contract f z = 0) : f = 0 := by
  apply variation_trivial p f df
  apply sep
  unfold character
  rw [variation_product,zero,map_zero,mul_zero,add_zero]
  have eq : (includeLeft : DualNumber k →ₐ[k] DualNumber k ⊗[k] R).comp
      ((Algebra.ofId k (DualNumber k)).comp p) =
      (Algebra.ofId k (DualNumber k ⊗[k] R)).comp p := by
    ext a
    exact (includeLeft : DualNumber k →ₐ[k] DualNumber k ⊗[k] R).commutes (p a)
  rw [eq]

variable [FiniteDimensional k R]

theorem contraction_iff :
    Function.Injective (fun f : R →ₗ[k] k => contract f z) ↔
      Function.Surjective (fun f : R →ₗ[k] k => contract f z) := by
  have h : (fun f : R →ₗ[k] k => contract f z) =
      ⇑(transposeMap (TensorProduct.comm k R R z)) := by
    funext f
    change _ = contract f ((TensorProduct.comm k R R) ((TensorProduct.comm k R R) z))
    simp
  rw [h]
  exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := k) (V := R))

theorem separates_all (perfect : Function.Injective (fun f : R →ₗ[k] k => contract f z)) :
    Function.Injective (character z (A := A)) := by
  intro x y eq
  ext a
  obtain ⟨f,rfl⟩ := right ((contraction_iff z).mp perfect) a
  exact (coefficient z x f).symm.trans (by rw [eq,coefficient])

theorem dual_number_iff [IsAlgClosed k] (only : Subsingleton (R →ₐ[k] k)) (p : R →ₐ[k] k)
    (Δ : R →ₐ[k] R ⊗[k] R) (u : (R ⊗[k] R)ˣ)
    (multi : lift Δ u.val = lift includeLeft u.val * lift includeRight u.val) :
    Function.Injective (character u.val (A := DualNumber k)) ↔
      Function.Injective (fun f : R →ₗ[k] k => contract f u.val) := by
  refine ⟨fun sep => (contraction_iff _).mpr (perfect_of_tangent only p multi ?_),
    fun h => separates_all _ h⟩
  exact fun f t => derivative _ p sep f t.leibniz

end
end ACSP.Inversion.Cartier
