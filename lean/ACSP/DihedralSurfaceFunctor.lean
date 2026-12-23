import ACSP.DihedralBundlePullbacks

/-! # The action on the evaluation plane by restriction and cup product -/
namespace ACSP.Hermitian.Orders.AuxiliaryOrder
open Matrix Inversion Arithmetic.Dihedral Form.UnitPair.Frame Module
noncomputable section
variable {D V C k : Type} [DivisionRing D] [StarRing D] [CharZero D]
    [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ}
    {r : ℕ} (A : AuxiliaryOrder D r) (F : P.Frame m)
    [Field k] [AddCommGroup C]
    {B : PicardAction (inclusion A.S) (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
    (U W : PullbackSpaces B k)
local notation "J" => Fin 3 ⊕ Fin m
local notation "ι" => inclusion A.S
local notation "Δ" => F.levelTwo (ι)
local notation "mat" => F.integralRep (ι)
local notation "β" => Matrix.scalar (Fin 3 ⊕ Fin m) A.b
local notation "L" => R.bundle
local notation "Lₚ" => A.p • R.bundle

open scoped Matrix.Module
variable {G N : Type} [AddCommGroup G] [Module k G] [AddCommGroup N] [Module k N]
    (E : OriginSequence U W R.bundle G) (zero : ∀ x, E.ev x = 0)
    {S : Evaluation k N k} (Z : SurfaceCoordinates (E.evaluation zero) S)
    (Q : SquarePullback k)

/-- On the surface use pullback on H¹ of the structure sheaf, on
sections of the restricted bundle, and on H¹ with the point ideal.
Test the first pullback by restricting to each coordinate curve. -/
structure SurfaceMaps (W : PullbackSpaces B k)
    {E : OriginSequence U W R.bundle G} {zero : ∀ x, E.ev x = 0}
    (Z : SurfaceCoordinates (E.evaluation zero) S) (Q : SquarePullback k)
    (f : Matrix (Fin 3 ⊕ Fin m) (Fin 3 ⊕ Fin m) A.S)
    (hf : B.pull f R.bundle = R.bundle) (a b : ℤ × ℤ) where
  onO : (k × k) →ₗ[k] k × k
  horizontal : ∀ w, (onO w).1 = Q.along a.1 b.1 w
  vertical : ∀ w, (onO w).2 = Q.along a.2 b.2 w
  onH : N →ₗ[k] N
  onSections : k →ₗ[k] k
  restrict : ∀ x, Z.res (W.pull f hf x) = onH (Z.res x)
  cup : ∀ w, onH (Z.multiply w) = onSections 1 • Z.multiply (onO w)

variable [CharZero Dᵐᵒᵖ] [NeZero (2 : k)]

def evaluationPlane
    (maps : ∀ f (hf : B.pull f R.bundle = R.bundle) a b,
      (∀ x y : A.S, f • surfacePoint m x y =
        surfacePoint m (integerRow a x y) (integerRow b x y)) →
      Nonempty (SurfaceMaps A R U W Z Q f hf a b)) :
    Plane (A.onEvaluation F R U W E zero) (F.reflection (ι)) (F.shear (ι)) := by
  refine F.surfacePlane (ι) _ Z Q (MonoidHom.id (Δ)) A.S ?_ rfl rfl
  intro g a b rows
  obtain ⟨t⟩ := maps ((mat) g⁻¹) (R.invariant F g⁻¹) a b rows
  refine ⟨⟨t.onH,t.onSections,t.restrict,?_⟩⟩
  intro c w
  have e : t.onO w = Q.pull a b w := Prod.ext (t.horizontal w) (t.vertical w)
  have h : t.onSections c = c * t.onSections 1 := by
    simpa using t.onSections.map_smul c (1 : k)
  rw [map_smul,t.cup,e,h,mul_smul]

end
end ACSP.Hermitian.Orders.AuxiliaryOrder
