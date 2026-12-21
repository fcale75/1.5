import ACSP.ThetaLiftCoordinates

/-! # The multiplication law on a single pair of universal lifts -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (φ : X ⟶ Y) [IsMonHom φ]
namespace ThetaScheme
variable {φ} (H : ThetaScheme φ)
open KernelCoordinates
variable [IsCommMonObj X] (D : KernelCoordinates φ)
local notation "R" => D.R
local notation "R₂" => D.R ⊗[k] D.R
local notation "R₃" => D.R ⊗[k] (D.R ⊗[k] D.R)

variable [IsLocalRing D.R] {J : Type}
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

omit [IsCommMonObj X] in
theorem evaluate_natural (M : Matrix J J D.R) (i : A →ₐ[k] B) (x : base k A ⟶ H.T) :
    H.evaluate D M (H.pull i x) = (H.evaluate D M x).map i := by
  have comp (j : D.R →ₐ[k] A) :
      H.pull i (H.pull j (H.sectionPoint D)) = H.pull (i.comp j) (H.sectionPoint D) := by
    change change i ≫ change j ≫ _ = change (i.comp j) ≫ _
    rw [change_comp,Category.assoc]
  have sc (a : Aˣ) : H.pull i (H.scalar A a) = H.scalar B (Units.map i.toMonoidHom a) :=
    H.natural _ _
  rw [H.point_eq D x,map_mul,sc,comp,evaluate_at,evaluate_at]
  ext a b
  simp [Matrix.smul_apply,smul_eq_mul]

omit [IsCommMonObj X] in
theorem evaluate_scalar (M : Matrix J J D.R) (a : Aˣ) (x : base k A ⟶ H.T) :
    H.evaluate D M (H.scalar A a * x) = a.val • H.evaluate D M x := by
  rw [H.point_eq D x,← _root_.mul_assoc,← map_mul,evaluate_at,evaluate_at,
    Units.val_mul,mul_smul]

variable [Fintype J] (M : Matrix J J D.R)

def productLaw : Prop :=
  H.evaluate D M (H.pull includeLeft (H.sectionPoint D) *
    H.pull includeRight (H.sectionPoint D) : base k (R₂) ⟶ H.T) =
      M.map (includeLeft : D.R →ₐ[k] R₂) * M.map (includeRight : D.R →ₐ[k] R₂)

omit [IsCommMonObj X] in
theorem evaluate_pair (law : H.productLaw D M) (f g : D.R →ₐ[k] A) :
    H.evaluate D M (H.pull f (H.sectionPoint D) * H.pull g (H.sectionPoint D)) =
      M.map f * M.map g := by
  have comp (j : D.R →ₐ[k] R₂) :
      H.pull (productMap f g) (H.pull j (H.sectionPoint D)) =
        H.pull ((productMap f g).comp j) (H.sectionPoint D) := by
    change change _ ≫ change _ ≫ _ = change (_root_.AlgHom.comp _ _) ≫ _
    rw [change_comp,Category.assoc]
  have pair := congrArg (fun t => Matrix.map t (productMap f g)) law
  rw [← evaluate_natural,map_mul,comp,comp,Algebra.TensorProduct.productMap_left,
    Algebra.TensorProduct.productMap_right,Matrix.map_mul] at pair
  have left : (M.map (includeLeft : D.R →ₐ[k] R₂)).map (productMap f g) = M.map f := by
    ext a b; simp
  have right : (M.map (includeRight : D.R →ₐ[k] R₂)).map (productMap f g) = M.map g := by
    ext a b; simp
  rwa [left,right] at pair

omit [IsCommMonObj X] in
theorem evaluate_mul (law : H.productLaw D M) (x y : base k A ⟶ H.T) :
    H.evaluate D M (x * y) = H.evaluate D M x * H.evaluate D M y := by
  rw [H.point_eq D x,H.point_eq D y,_root_.mul_assoc,
    ← _root_.mul_assoc (H.pull _ _), (H.central A _ _).symm.eq,
    _root_.mul_assoc (H.scalar A (H.coefficient D y)),evaluate_scalar,evaluate_scalar,
    evaluate_pair H D M law,evaluate_at,evaluate_at,Matrix.smul_mul,Matrix.mul_smul]

end ThetaScheme
end
end ACSP.Inversion
