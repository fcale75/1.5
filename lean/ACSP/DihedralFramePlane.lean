import ACSP.DihedralSurfaceCoordinates
import ACSP.DihedralProductRows
import ACSP.DihedralPlaneSign

/-! # The two reflections from the product action

The action is on the left. Hence the two rows used on cohomology
are those of the inverse automorphism on the surface.
-/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix MulOpposite
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
variable {O : Type} [Ring O] [StarRing O] (ι : OrderEmbedding O D)
open scoped Matrix.Module
variable {T : Type} [AddCommGroup T] [Module O T]


open Arithmetic.Dihedral Inversion

def surfacePoint (m : ℕ) (x y : T) : (Fin 3 ⊕ Fin m) → T :=
  Sum.elim ![x,y,0] 0

def integerRow (a : ℤ × ℤ) (x y : T) : T := a.1 • x + a.2 • y

def surfaceRows (T : Type) [AddCommGroup T] [Module O T]
    (g : A.levelTwo ι) (a b : ℤ × ℤ) : Prop :=
  ∀ x y : T, A.productAction ι T g⁻¹ (surfacePoint m x y) =
    surfacePoint m (integerRow a x y) (integerRow b x y)

variable [CharZero Dᵐᵒᵖ]

theorem reflect_rows : A.surfaceRows ι T (A.reflection ι) (1,0) (0,-1) := by
  intro x y
  apply (A.productAction ι T (A.reflection ι)).injective
  rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
  simp [surfacePoint,integerRow,product_reflection]

theorem inverse_rows : A.surfaceRows ι T (A.shear ι) (1,2) (0,1) := by
  intro x y
  unfold surfacePoint
  rw [A.surface_inverse]
  simp [integerRow,two_smul]

variable {k M Z N R : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup Z]
    [Module k Z] [AddCommGroup N] [Module k N] [Group R]
    {L : Evaluation k M Z} {S : Evaluation k N k} (B : Action L R)
    (C : SurfaceCoordinates L S) (Q : SquarePullback k)
    (e : B.Δ →* A.levelTwo ι)

/-- Naturality on all elements carrying the surface to itself by
integer rows. There is no prescribed action on either cohomology line. -/
def surfacePlane [NeZero (2 : k)] (T : Type) [AddCommGroup T] [Module O T]
    (natural : ∀ g a b, A.surfaceRows ι T (e g) a b →
      Nonempty (C.Natural Q (B.middle g) a b))
    {s u : B.Δ} (hs : e s = A.reflection ι) (hu : e u = A.shear ι) :
    Plane B s u where
  P := C.coords
  h := 2
  ne := NeZero.ne _
  diagonal := by
    obtain ⟨h⟩ := natural s (1,0) (0,-1) (hs.symm ▸ A.reflect_rows ι (T := T))
    exact ⟨h.sections 1,fun w => by rw [C.transport h,Q.reflection]⟩
  shear := by
    obtain ⟨h⟩ := natural u (1,2) (0,1) (hu.symm ▸ A.inverse_rows ι (T := T))
    exact ⟨h.sections 1,fun w => by rw [C.transport h,Q.inverse_shear]⟩

end
end ACSP.Hermitian.Form.UnitPair.Frame
