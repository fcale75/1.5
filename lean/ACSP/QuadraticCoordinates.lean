import ACSP.FrameCoordinates

/-!
# Linear maps between the two sets of rational coordinates

In the unitary frame, the first column of the two by two block
recovers the first two quaternion coordinates. The other two
coordinates vanish on the special unitary subgroup.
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

abbrev Position := Fin 3 × Fin 3 × Fin 2 × Fin 2

def expand (a : F) : (Index → F) →ₗ[F] (Position → F) where
  toFun x p :=
    let u := x (p.2.1,p.1,0)
    let w := x (p.2.1,p.1,1)
    !![u,a*w; w,u] p.2.2.1 p.2.2.2
  map_add' x y := by
    funext ⟨i,j,k,l⟩
    fin_cases k <;> fin_cases l <;> simp [mul_add]
  map_smul' r x := by
    funext ⟨i,j,k,l⟩
    fin_cases k <;> fin_cases l <;> simp
    ring

def contract (F : Type) [Field F] : (Position → F) →ₗ[F] (Index → F) where
  toFun y p := ![y (p.2.1,p.1,0,0),y (p.2.1,p.1,1,0),0,0] p.2.2
  map_add' y z := by
    funext ⟨i,j,k⟩
    fin_cases k <;> simp
  map_smul' r y := by
    funext ⟨i,j,k⟩
    fin_cases k <;> simp

variable (z : B.PlaneFrame d)
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

def forward := (expand B.a).comp (inBasis z).toLinearMap
def backward := (inBasis z).symm.toLinearMap.comp (contract F)

def positions (B : QuaternionModel F D) (x : GL (Fin 3) (QuadraticAlgebra F B.a 0))
    (p : Position) : F :=
  regular B.a (x.val p.1 p.2.1) p.2.2.1 p.2.2.2

theorem tuple_quad (B : QuaternionModel F D) (x : QuadraticAlgebra F B.a 0) :
    B.vector.symm (B.quad x) = ![x.re,x.im,0,0] := by
  change QuaternionAlgebra.linearEquivTuple B.a 0 B.b (B.equiv (B.quad x)) = _
  rw [B.quad_apply]
  rfl

theorem forward_on_group (y : specialGroup z) :
    forward z (coefficients B d y.val) = positions B (frameInclusion z y).2 := by
  funext ⟨i,j,k,l⟩
  change !![inBasis z _ (j,i,0), B.a * inBasis z _ (j,i,1);
    inBasis z _ (j,i,1),inBasis z _ (j,i,0)] k l = _
  rw [columns_in_basis,columns_in_basis,tuple_quad]
  rfl

theorem backward_on_group (y : specialGroup z) :
    backward z (positions B (frameInclusion z y).2) = coefficients B d y.val := by
  apply (inBasis z).injective
  change inBasis z ((inBasis z).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  funext ⟨j,i,k⟩
  rw [columns_in_basis,tuple_quad]
  rfl

end
end ACSP.Picard.Sim.Away
