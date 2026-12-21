import ACSP.FiniteKernelPoints
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! # Adding two infinitesimal displacements about a common point

The entries of a triple agree modulo I. Sending (a,b,c) to a-b+c
is multiplicative because the cross terms belong to I². -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k A R : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (I : Ideal A)
set_option maxHeartbeats 1800000

def triples (k : Type) [Field k] {A : Type} [CommRing A] [Algebra k A] (I : Ideal A) :
    Subalgebra k (Fin 3 → A) where
  carrier := {v | ∀ i, Ideal.Quotient.mk I (v i) = Ideal.Quotient.mk I (v 1)}
  add_mem' := by
    intro v w hv hw i
    simp only [Pi.add_apply,map_add,hv i,hw i]
  mul_mem' := by
    intro v w hv hw i
    simp only [Pi.mul_apply,map_mul,hv i,hw i]
  algebraMap_mem' := by intro a i; rfl

def proj (k : Type) [Field k] {A : Type} [CommRing A] [Algebra k A] (I : Ideal A) (i : Fin 3) :
    triples k I →ₐ[k] A :=
  (Pi.evalAlgHom k (fun _ : Fin 3 => A) i).comp (triples k I).val

theorem proj_surjective (k : Type) [Field k] {A : Type} [CommRing A] [Algebra k A] (I : Ideal A) (i : Fin 3) :
    Function.Surjective (proj k I i) :=
  fun a => ⟨⟨fun _ => a,fun _ => rfl⟩,rfl⟩

theorem product_zero (sq : I^2 = ⊥) {a b : A} (ha : a ∈ I) (hb : b ∈ I) : a*b = 0 := by
  have h := Ideal.mul_mem_mul ha hb
  rwa [← pow_two,sq,Ideal.mem_bot] at h

def combine (k : Type) [Field k] {A : Type} [CommRing A] [Algebra k A] (I : Ideal A) (sq : I^2 = ⊥) :
    triples k I →ₐ[k] A where
  toFun x := x.val 0 - x.val 1 + x.val 2
  map_zero' := by change (0:A) - 0 + 0 = 0; ring
  map_one' := by change (1:A) - 1 + 1 = 1; ring
  map_add' := by
    intro x y
    simp only [Subalgebra.coe_add,Pi.add_apply]
    ring
  map_mul' := by
    intro x y
    simp only [Subalgebra.coe_mul,Pi.mul_apply]
    have mem (z : triples k I) (i : Fin 3) : z.val i - z.val 1 ∈ I :=
      Ideal.Quotient.eq.mp (z.property i)
    linear_combination -(product_zero I sq (mem x 0) (mem y 2)) -
      (product_zero I sq (mem x 2) (mem y 0))
  commutes' a := by
    change algebraMap k A a - algebraMap k A a + algebraMap k A a = _
    ring

theorem square_kernel {x : triples k I} (sq : I^2 = ⊥)
    (zero : proj k I 1 x = 0) : x^2 = 0 := by
  apply Subtype.ext
  funext i
  change x.val i ^ 2 = 0
  have mem : x.val i ∈ I := by
    have h := Ideal.Quotient.eq.mp (x.property i)
    change x.val 1 = 0 at zero
    rwa [zero,sub_zero] at h
  rw [pow_two]
  exact product_zero I sq mem mem

end
end ACSP.Inversion.SquareZero
