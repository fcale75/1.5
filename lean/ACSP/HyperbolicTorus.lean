import ACSP.QuaternionScalarPoints

/-! # A split torus over the ground field

The homomorphisms are natural on all commutative K-algebras. Two matrix
coefficients pull back to t and t⁻¹, the generators of the coordinate
ring of the multiplicative group.
-/
namespace ACSP.Hermitian.ScalarPoints
open scoped Quaternion
noncomputable section
variable {K R S I : Type} [Field K] [CommRing R] [CommRing S] [Fintype I]
    (a b : K) (d : I → Kˣ)

structure SplitLine where
  action : ∀ {R : Type} [CommRing R] (s : K →+* R), Rˣ →* (diagonal a b s d).group
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] (s : K →+* R) (t : K →+* S)
      (f : R →+* S) (hf : f.comp s = t) (r : Rˣ) (z : I → Coeff a b s),
    let g := change a b s t f hf
    g ∘ (action s r).val z = (action t (Units.map f.toMonoidHom r)).val (g ∘ z)
  faithful : ∀ {R : Type} [CommRing R] (s : K →+* R), Function.Injective (action s)

variable {a b d} (s : K →+* R) (t : K →+* S)

def extendVector (x : I → Coeff a b (RingHom.id K)) : I → Coeff a b s :=
  change a b (RingHom.id K) s s (by ext; rfl) ∘ x

omit [Fintype I] in
theorem extendVector_change (f : R →+* S) (hf : f.comp s = t)
    (x : I → Coeff a b (RingHom.id K)) :
    change a b s t f hf ∘ extendVector s x = extendVector t x := by
  subst t
  rfl

variable {x y : I → Coeff a b (RingHom.id K)}
    (h : (diagonal a b (RingHom.id K) d).HyperbolicPair x y)

include h in
theorem extendVector_pair :
    (diagonal a b s d).HyperbolicPair (extendVector s x) (extendVector s y) :=
  change_pair s (t := s) (by ext; rfl) h

def dilation : Rˣ →* (diagonal a b s d).group :=
  (extendVector_pair s h).torus (scalar_star a b s)

theorem dilation_natural (f : R →+* S) (hf : f.comp s = t) (r : Rˣ) (z : I → Coeff a b s) :
    let g := change a b s t f hf
    g ∘ (dilation s h r).val z = (dilation t h (Units.map f.toMonoidHom r)).val (g ∘ z) := by
  have e := change_scale (d := d) f hf (extendVector s x) (extendVector s y) z r.val r.inv
  dsimp only at e
  rw [extendVector_change s t f hf,extendVector_change s t f hf] at e
  exact e

set_option maxHeartbeats 1200000 in
theorem recover (r : Rˣ) :
    let H := diagonal a b s d
    let T := (dilation s h r).val
    let X := extendVector s x
    let Y := extendVector s y
    (H.h (T X) Y).re = r.val ∧ (H.h (T Y) X).re = r.inv := by
  let m := algebraMap R (Coeff a b s)
  have p := extendVector_pair s h
  have e₁ : (diagonal a b s d).h ((dilation s h r).val (extendVector s x)) (extendVector s y)
      = m r.val := ((p.scale_coords (m r.val) (m r.inv) (extendVector s x)).1).trans
        (by rw [p.2.2.1,one_mul])
  have e₂ : (diagonal a b s d).h ((dilation s h r).val (extendVector s y)) (extendVector s x)
      = m r.inv := ((p.scale_coords (m r.val) (m r.inv) (extendVector s y)).2).trans
        (by rw [p.2.2.2,one_mul])
  exact ⟨congrArg QuaternionAlgebra.re e₁,congrArg QuaternionAlgebra.re e₂⟩

theorem dilation_injective : Function.Injective (dilation s h) := by
  intro r l e
  apply Units.ext
  have a' := (recover s h r).1
  rw [← a',e]
  exact (recover s h l).1

def hyperbolicLine : SplitLine a b d where
  action s := dilation s h
  natural s t := dilation_natural s t h
  faithful s := dilation_injective s h

end
end ACSP.Hermitian.ScalarPoints
