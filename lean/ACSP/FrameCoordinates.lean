import ACSP.AdeleEntries
import ACSP.RationalFrameMatrix
import ACSP.BlockDiagonal

/-!
# Writing a quaternionic linear map in a basis

The four coefficients of every entry are linear functions over
the base field. In a unitary frame the last two coefficients
vanish, and the first two are the entries of the first column
of the matrix of the quadratic element.
-/
namespace ACSP.Picard.Sim.Away
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain
open Arithmetic AmbientPlane.LocalActions
open scoped Matrix NumberField.AdeleRing
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
local notation "V" => Fin 3 → D
local notation "E" => QuadraticAlgebra F B.a 0

def linearCoordinates (B : QuaternionModel F D) (b : Basis (Fin 3) D (Fin 3 → D)) :
    Module.End D (V) ≃ₗ[F] (Index → F) where
  toFun f p := B.vector.symm (b.equivFun (f (b p.1)) p.2.1) p.2.2
  invFun x := b.constr F (fun j =>
    b.equivFun.symm (fun i => B.vector (fun k => x (j,i,k))))
  left_inv f := by
    apply b.ext
    intro j
    rw [Basis.constr_basis]
    simp
  right_inv x := by
    funext p
    dsimp only
    rw [Basis.constr_basis,LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
  map_add' f g := by
    funext p
    simp
  map_smul' r f := by
    funext p
    change B.vector.symm ((b.equivFun.restrictScalars F) (r • f (b p.1)) p.2.1) p.2.2 = _
    rw [map_smul,Pi.smul_apply,map_smul]
    rfl

theorem standard_coordinates (g : (B.hermitian d).group) :
    linearCoordinates B (Pi.basisFun D (Fin 3)) g.val.toLinearMap = coefficients B d g := by
  funext p
  change B.vector.symm ((Pi.basisFun D (Fin 3)).equivFun _ p.2.1) p.2.2 = _
  rw [Pi.basisFun_equivFun]
  rfl

variable (z : B.PlaneFrame d)
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

def inBasis : (Index → F) ≃ₗ[F] (Index → F) :=
  (linearCoordinates B (Pi.basisFun D (Fin 3))).symm.trans
    (linearCoordinates B (z.basis (B.first_norm d) (by simp)))

theorem columns_in_basis (y : specialGroup z) (i j : Fin 3) (k : Fin 4) :
    inBasis z (coefficients B d y.val) (j,i,k) =
      B.vector.symm (B.quad ((frameInclusion z y).2.val i j)) k := by
  let b := z.basis (B.first_norm d) (by simp)
  obtain ⟨X,eq,act⟩ := inFrame_columns (B.hermitian d) B.quad.toRingHom z.vectors
    b (basis_vectors z) y
  change frameInclusion z y = _ at eq
  have v : z.vectors = ⇑b := basis_vectors z
  have c : b.equivFun (y.val.val (b j)) i = B.quad (X.val i j) := by
    rw [← congrFun v j,act j,v,← Form.columns_basis B.quad.toRingHom b X j]
    exact Form.coordinate B.quad.toRingHom b X i j
  rw [← standard_coordinates,inBasis,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,eq]
  change B.vector.symm (b.equivFun (y.val.val (b j)) i) k = _
  rw [c]
  rfl

end
end ACSP.Picard.Sim.Away
