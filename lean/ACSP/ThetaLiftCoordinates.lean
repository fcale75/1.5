import ACSP.ThetaLiftAction

/-! # Writing every point as a scalar times the pullback of one lift -/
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

def sectionPoint := (H.lift_point (universal D)).choose

omit [IsCommMonObj X] in
theorem section_over (f : D.R →ₐ[k] A) :
    (H.extension A).q (H.pull f (H.sectionPoint D)) = D.pointEquivalence A f := by
  have nat (x : base k D.R ⟶ H.T) :
      (H.extension A).q (H.pull f x) = pullPoint φ f ((H.extension D.R).q x) :=
    Subtype.ext (Category.assoc _ _ _)
  rw [nat,sectionPoint,(H.lift_point (universal D)).choose_spec,universal_pull]

def coordinate (x : base k A ⟶ H.T) : D.R →ₐ[k] A :=
  (D.pointEquivalence A).symm ((H.extension A).q x)

omit [IsCommMonObj X] in
theorem write_point (x : base k A ⟶ H.T) : ∃ a : Aˣ,
    x = H.scalar A a * H.pull (H.coordinate D x) (H.sectionPoint D) := by
  apply (H.extension A).scalar_difference
  rw [section_over,coordinate,Equiv.apply_symm_apply]

def coefficient (x : base k A ⟶ H.T) : Aˣ :=
  (H.write_point D x).choose

omit [IsCommMonObj X] in
theorem point_eq (x : base k A ⟶ H.T) :
    x = H.scalar A (H.coefficient D x) * H.pull (H.coordinate D x) (H.sectionPoint D) :=
  (H.write_point D x).choose_spec

omit [IsCommMonObj X] in
theorem unique_coefficients (a : Aˣ) (f : D.R →ₐ[k] A) (x : base k A ⟶ H.T)
    (hx : x = H.scalar A a * H.pull f (H.sectionPoint D)) :
    H.coordinate D x = f ∧ H.coefficient D x = a := by
  have ker : (H.extension A).q (H.scalar A a) = 1 :=
    ((H.extension A).exactness _).mpr ⟨a,rfl⟩
  have e : H.coordinate D x = f := by
    rw [coordinate,hx,map_mul,ker,_root_.one_mul,section_over,Equiv.symm_apply_apply]
  have eq := (H.point_eq D x).symm.trans hx
  rw [e] at eq
  exact ⟨e,H.injective A (mul_right_cancel eq)⟩

def evaluate (M : Matrix J J D.R) (x : base k A ⟶ H.T) : Matrix J J A :=
  (H.coefficient D x).val • M.map (H.coordinate D x)

omit [IsCommMonObj X] in
theorem evaluate_at (M : Matrix J J D.R) (a : Aˣ) (f : D.R →ₐ[k] A) :
    H.evaluate D M (H.scalar A a * H.pull f (H.sectionPoint D)) = a.val • M.map f := by
  obtain ⟨e,h⟩ := H.unique_coefficients D a f _ rfl
  rw [evaluate,e,h]

omit [IsCommMonObj X] in
theorem evaluate_pull (M : Matrix J J D.R) (f : D.R →ₐ[k] A) :
    H.evaluate D M (H.pull f (H.sectionPoint D)) = M.map f := by
  simpa using H.evaluate_at D M 1 f

end ThetaScheme
end
end ACSP.Inversion
