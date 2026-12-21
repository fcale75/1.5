import ACSP.ColumnAction

/-!
# Unitary matrices in a quaternionic basis

Use a form linear in its first variable. Its Gram matrix in the
new basis is the product Mᵀ G conjugate(M), in that order.
-/
namespace ACSP.Hermitian.Form
open Matrix Module
open scoped Matrix

variable {K D V : Type*} [CommRing K] [Ring D] [StarRing D] [AddCommGroup V] [Module D V]
    (H : Form D V)

theorem gram_sum {I : Type*} [Fintype I] (a c : I → D) (v w : I → V) :
    H.h (∑ i, a i • v i) (∑ j, c j • w j) =
    ∑ j, ∑ i, a i * H.h (v i) (w j) * star (c j) := by
  let L (y : V) : V →+ D := AddMonoidHom.mk' (fun x => H.h x y) (fun _ _ => H.add _ _ y)
  let R (x : V) : V →+ D := AddMonoidHom.mk' (H.h x) (H.add_right x)
  change R _ _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change H.h _ (c j • w j) = _
  rw [H.mul_right]
  change L (w j) _ * _ = _
  rw [map_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * star (c j)) (H.mul _ _ _)

theorem preserves_iff {I : Type*} [Fintype I] (b : Basis I D V) (g : V ≃ₗ[D] V) :
    H.Preserves g ↔ ∀ i j, H.h (g (b i)) (g (b j)) = H.h (b i) (b j) := by
  refine ⟨fun h i j => h _ _,fun h x y => ?_⟩
  rw [← b.sum_repr x,← b.sum_repr y,map_sum,map_sum]
  simp only [map_smul]
  rw [H.gram_sum (b.repr x) (b.repr y) (fun i => g (b i)) (fun j => g (b j)),
    H.gram_sum (b.repr x) (b.repr y) b b]
  simp only [h]

variable (b : Basis (Fin 3) D V) (ι : K →+* D) (bar : K →+* K) (G : Matrix (Fin 3) (Fin 3) K)
    (st : ∀ a, star (ι a) = ι (bar a)) (gram : ∀ i j, H.h (b i) (b j) = ι (G i j))

include st gram in
theorem gram_image (M : SpecialLinearGroup (Fin 3) K) (i j : Fin 3) :
    H.h (columnAction ι b M (b i)) (columnAction ι b M (b j)) =
      ι ((M.valᵀ * G * bar.mapMatrix M.val) i j) := by
  rw [columnAction_apply,columnAction_apply]
  unfold combine
  rw [H.gram_sum (fun l => ι (M.val l i)) (fun l => ι (M.val l j)) b b]
  simp only [gram,st,Matrix.mul_apply,transpose_apply,Finset.sum_mul,
    RingHom.mapMatrix_apply,Matrix.map_apply,map_sum,map_mul]

include st gram in
theorem unitary_iff (inj : Function.Injective ι) (M : SpecialLinearGroup (Fin 3) K) :
    H.Preserves (columnAction ι b M) ↔ M.valᵀ * G * bar.mapMatrix M.val = G := by
  rw [H.preserves_iff b]
  simp only [H.gram_image b ι bar G st gram,gram,inj.eq_iff]
  exact Matrix.ext_iff

end ACSP.Hermitian.Form
