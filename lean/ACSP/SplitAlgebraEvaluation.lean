import ACSP.SplitSurfaceGroup
import Mathlib.RingTheory.TensorProduct.Pi

/-! # Splitting after extension to an arbitrary algebra of the splitting field

Apply the tensor product with S to the evaluation isomorphism over K.
No reducedness or flatness of the test ring is assumed.
-/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra Auxiliary
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "C" => Fintype.card (T) = Module.finrank ℚ E
local notation "B" => K ⊗[ℚ] (QuadraticAlgebra F a 0)
variable (S : Type) [CommRing S] [Algebra K S] [Algebra ℚ S] [IsScalarTower ℚ K S]
local notation "R" => S ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "L" => GL (Fin 3) S
local notation "U" => GL (Fin 3) (R)
variable (d : Fin 3 → Fˣ)

def evaluateOver (count : C) : (R) ≃ₐ[S] ((T) → S) := by
  classical
  let e := AlgEquiv.ofBijective (evaluation ℚ E K) (evaluation_bijective ℚ E K count)
  exact (Algebra.TensorProduct.cancelBaseChange ℚ K S S E).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e).trans
      ((Algebra.TensorProduct.piRight K S S (fun _ : T => K)).trans
        (AlgEquiv.piCongrRight (fun _ => Algebra.TensorProduct.rid K S S))))

theorem evaluate_tensor (count : C) (x : S) (b : E) (τ : T) :
    evaluateOver S count (x ⊗ₜ[ℚ] b) τ = τ b • x := by
  change Algebra.TensorProduct.rid K S S
    (x ⊗ₜ[K] component τ ((1:K) ⊗ₜ[ℚ] b)) = _
  rw [Algebra.TensorProduct.rid_tmul,component,AlgHom.liftEquiv_tmul,one_smul]

def atEmbedding (count : C) (τ : T) : (R) →+* S :=
  (Pi.evalRingHom _ τ).comp (evaluateOver S count).toRingEquiv.toRingHom

theorem at_tensor (count : C) (x : S) (b : E) (τ : T) :
    atEmbedding S count τ (x ⊗ₜ[ℚ] b) = τ b • x :=
  evaluate_tensor S count x b τ

def starOver (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (S : Type)
    [CommRing S] [Algebra ℚ S] :
    S ⊗[ℚ] (QuadraticAlgebra F a 0) →ₐ[S] S ⊗[ℚ] (QuadraticAlgebra F a 0) :=
  Algebra.TensorProduct.map (AlgHom.id S S) starRingAut.toRatAlgEquiv.toAlgHom

theorem at_star (count : C) (τ : T) (z : R) :
    atEmbedding S count τ (starOver a S z) = atEmbedding S count (bar τ) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul x b =>
    rw [starOver,Algebra.TensorProduct.map_tmul,at_tensor,at_tensor]
    rfl

variable {S} {S' : Type} [CommRing S'] [Algebra K S'] [Algebra ℚ S'] [IsScalarTower ℚ K S']
theorem at_natural (count : C) (τ : T) (f : S →ₐ[K] S') (z : R) :
    atEmbedding S' count τ (Algebra.TensorProduct.map (f.restrictScalars ℚ) (AlgHom.id ℚ E) z) =
      f (atEmbedding S count τ z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x b =>
    rw [Algebra.TensorProduct.map_tmul,at_tensor,at_tensor,map_smul]
    rfl

end
end ACSP.Picard.Sim.Geometric
