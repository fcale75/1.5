import ACSP.DihedralDivisorRestriction
import ACSP.DihedralSquarePullback

/-! # Coordinates from restriction to S and the y-axis

Use the basis of H¹(S,M(y)) given by the chosen class on the x-axis
times the section of M(y). On the y-axis itself the ideal of the
point cancels M, and multiplication by its section becomes the
identity. These two tests detect both coordinates without computing
the cokernel on the surface.
-/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
variable {k : Type} [Field k]
variable {M Z N : Type} [AddCommGroup M] [Module k M] [AddCommGroup Z] [Module k Z]
    [AddCommGroup N] [Module k N] {D : Evaluation k M Z} {S : Evaluation k N k}

structure SurfaceCoordinates (D : Evaluation k M Z) (S : Evaluation k N k) where
  divisor : DivisorRestriction k Z k
  res : M →ₗ[k] N
  base : ∀ a, res (D.ι a) = S.ι a
  right : ∀ x, S.π (res x) = divisor.extras (divisor.toDivisor (D.π x))
  multiply : (k × k) →ₗ[k] N
  axis : N →ₗ[k] k
  forget : ∀ w, S.π (multiply w) = w.1
  vertical : ∀ w, axis (multiply w) = w.2

namespace SurfaceCoordinates
variable (C : SurfaceCoordinates D S)

def tests : N →ₗ[k] k × k := S.π.prod C.axis

theorem read (w : k × k) : C.tests (C.multiply w) = w :=
  Prod.ext (C.forget w) (C.vertical w)

theorem full : Function.Bijective C.multiply :=
  section_bijective S LinearMap.id (fun _ _ h => h) C.multiply
    (Function.LeftInverse.injective C.read)

def restriction : M ≃ₗ[k] N := (C.divisor.comparison C.res C.base C.right).equiv

def coords : M ≃ₗ[k] k × k :=
  C.restriction.trans (LinearEquiv.ofBijective C.multiply C.full).symm

theorem recover (x : M) : C.multiply (C.coords x) = C.res x :=
  (LinearEquiv.ofBijective C.multiply C.full).apply_symm_apply (C.res x)

theorem formula (x : M) : C.coords x = (C.divisor.extras (C.divisor.toDivisor (D.π x)),
    C.axis (C.res x)) := by
  rw [← C.read (C.coords x),C.recover]
  exact Prod.ext (C.right x) rfl

/-- Compatibility of restriction and multiplication with pullback.
The map on sections of M(y) is expressed in the section basis. -/
structure Natural (C : SurfaceCoordinates D S) (P : SquarePullback k)
    (g : M ≃ₗ[k] M) (u v : ℤ × ℤ) where
  middle : N →ₗ[k] N
  sections : k →ₗ[k] k
  restrict : ∀ x, C.res (g x) = middle (C.res x)
  product : ∀ (a : k) w, middle (a • C.multiply w) =
    sections a • C.multiply (P.pull u v w)

theorem transport {P : SquarePullback k} {g : M ≃ₗ[k] M} {u v : ℤ × ℤ}
    (h : C.Natural P g u v) (x : M) :
    C.coords (g x) = h.sections 1 • P.pull u v (C.coords x) := by
  apply C.full.1
  rw [C.recover,h.restrict,← C.recover x,map_smul,← h.product,one_smul]

end SurfaceCoordinates
end
end ACSP.Arithmetic.Dihedral
