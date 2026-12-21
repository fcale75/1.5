import ACSP.TraceZero
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Spectral support of a cyclic subquotient

If the center acts on a simple quotient through λ, the image of
the generator in the localization at ker λ is nonzero. It suffices
to test denominators on this one vector in the original tower.
No exactness theorem for localized invariants is needed here.
-/
namespace ACSP.Picard
open Matrix
open scoped Matrix

variable {Z k V : Type*} [CommRing Z] [Field k] [AddCommGroup V] [Module k V] [Module Z V]

def denominators (ζ : Z →+* k) : Submonoid Z where
  carrier := {z | ζ z ≠ 0}
  one_mem' := by change ζ 1 ≠ 0; rw [map_one]; exact one_ne_zero
  mul_mem' := fun {x y} hx hy => by
    change ζ (x*y) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hx hy

abbrev LocalizationAt (ζ : Z →+* k) (V : Type*) [AddCommGroup V] [Module Z V] :=
  LocalizedModule (denominators ζ) V

variable {G : Type*} [Group G] {ρ : G →* V ≃ₗ[k] V} {x : V}

def SimpleQuotient.central (Q : SimpleQuotient ρ x) (ζ : Z →+* k) : Prop :=
  ∀ z : Z, ∀ y : cyclic ρ x, ∃ h : z • y.val ∈ cyclic ρ x,
    Q.N.mkQ ⟨z • y.val,h⟩ = ζ z • Q.N.mkQ y

theorem SimpleQuotient.support (Q : SimpleQuotient ρ x) {ζ : Z →+* k}
    (scalar : Q.central ζ) :
    LocalizedModule.mk x (1 : denominators ζ) ≠ LocalizedModule.mk (0 : V) 1 := by
  intro e
  obtain ⟨z,hz⟩ := LocalizedModule.mk_eq.mp e
  rw [one_smul,one_smul,smul_zero] at hz
  obtain ⟨h,eq⟩ := scalar z.val (generator ρ x)
  have zero : (⟨_,h⟩ : cyclic ρ x) = 0 := Subtype.ext hz
  rw [zero,map_zero] at eq
  exact (smul_ne_zero (show ζ z.val ≠ 0 from z.property) Q.nz) eq.symm

/-- Naturality and the scalar character on the irreducible quotient
are the two assertions needed from the action of the center. -/
theorem SimpleQuotient.nonzero_localization (Q : SimpleQuotient ρ x) {ζ : Z →+* k}
    (scalar : Q.central ζ) : Nontrivial (LocalizationAt ζ V) :=
  ⟨_,_,Q.support scalar⟩

end ACSP.Picard
