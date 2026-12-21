import ACSP.ThetaWeight

/-!
# One-sided perfectness and the convolution identity

For a finite group scheme the two maps on linear duals have
transpose matrices. A single surjectivity assumption suffices.
The identity e(x,y+z) = e(x,y)e(x,z) then gives the formula
for convolution by applying two linear functionals.
-/
namespace ACSP.Inversion.Cartier
open Module TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
noncomputable section
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

theorem second_tmul (f : R →ₗ[k] k) (x y : R) :
    second f (x ⊗ₜ[k] y) = f y • x := by simp [second]

def transposeMap (e : R ⊗[k] R) : (R →ₗ[k] k) →ₗ[k] R where
  toFun f := second f e
  map_add' f g := by
    induction e using TensorProduct.inductionOn with
    | tmul x y => simp [second_tmul,add_smul]
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,add_add_add_comm]
  map_smul' c f := by
    induction e using TensorProduct.inductionOn with
    | tmul x y => simp [second_tmul,mul_smul]
    | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]

theorem right [FiniteDimensional k R] {e : R ⊗[k] R}
    (left : Function.Surjective (fun f : R →ₗ[k] k => contract f e)) :
    Function.Surjective (fun f : R →ₗ[k] k => second f e) := by
  change Function.Surjective (transposeMap e)
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := k) (V := R))).mp
  intro f g h
  change second f e = second g e at h
  apply LinearMap.ext
  intro x
  obtain ⟨l,rfl⟩ := left x
  exact (transpose l f e).symm.trans ((congrArg l h).trans (transpose l g e))

local notation "B" => R ⊗[k] R
local notation "C" => R ⊗[k] (R ⊗[k] R)

def lift (i : R →ₐ[k] B) : B →ₐ[k] C :=
  Algebra.TensorProduct.map (AlgHom.id k R) i

def test (f g : R →ₗ[k] k) : C →ₗ[k] R :=
  (TensorProduct.rid k R).toLinearMap.comp ((g.comp (contract f)).lTensor R)

theorem evaluate (f g : R →ₗ[k] k) (x : R) (y : B) :
    test f g (x ⊗ₜ[k] y) = g (contract f y) • x := by simp [test]

theorem sum (Δ : R →ₐ[k] B) (f g : R →ₗ[k] k) (e : B) :
    test f g (lift Δ e) = second (convolution Δ f g) e := by
  induction e using TensorProduct.inductionOn with
  | tmul x y => simp [lift,evaluate,second_tmul,convolution]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem product (f g : R →ₗ[k] k) (a b : B) :
    test f g (lift includeLeft a * lift includeRight b) = second f a * second g b := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,add_mul,add_mul,map_add,ha,hb]
  | tmul x y =>
    induction b using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,mul_add,mul_add,map_add,ha,hb]
    | tmul z t =>
      simp [lift,Algebra.TensorProduct.tmul_mul_tmul,evaluate,second_tmul,mul_smul]
      exact smul_comm _ _ _

theorem convolution_mul {Δ : R →ₐ[k] B} {e : B}
    (h : lift Δ e = lift includeLeft e * lift includeRight e) (f g : R →ₗ[k] k) :
    second (convolution Δ f g) e = second f e * second g e := by
  rw [← sum,h,product]

end
end ACSP.Inversion.Cartier
