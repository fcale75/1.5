import ACSP.SquareZeroOddLift
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Checking the infinitesimal lifting criterion over the ground field -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k R B : Type} [Field k] [CommRing R] [Algebra k R]
    [CommRing B] [Algebra k B] (f : R →ₐ[k] B)
set_option maxHeartbeats 2000000

def lifts : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A] (I : Ideal A), I^2 = ⊥ →
    ∀ (x : B →ₐ[k] A ⧸ I) (y : R →ₐ[k] A),
    (Ideal.Quotient.mkₐ k I).comp y = x.comp f →
    ∃! z : B →ₐ[k] A, (Ideal.Quotient.mkₐ k I).comp z = x ∧ z.comp f = y

theorem formally_etale (h : lifts f) :
    letI := f.toAlgebra
    Algebra.FormallyEtale R B := by
  let := f.toAlgebra
  have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  apply Algebra.FormallyEtale.iff_comp_bijective.mpr
  intro A _ _ I sq
  let := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let y := IsScalarTower.toAlgHom k R A
  have ex (x : B →ₐ[R] A ⧸ I) :=
    h A I sq (x.restrictScalars k) y
      (by ext r; exact (x.commutes r).symm)
  constructor
  · intro a b e
    let x := (Ideal.Quotient.mkₐ R I).comp a
    have eq := (ex x).unique (y₁ := a.restrictScalars k) (y₂ := b.restrictScalars k)
      ⟨rfl,by ext r; exact a.commutes r⟩
      ⟨by ext r; exact DFunLike.congr_fun e.symm r,by ext r; exact b.commutes r⟩
    exact AlgHom.ext fun r => DFunLike.congr_fun eq r
  · intro x
    obtain ⟨z,⟨red,base⟩,_⟩ := ex x
    let u : B →ₐ[R] A := { z.toRingHom with commutes' := fun r => DFunLike.congr_fun base r }
    exact ⟨u,AlgHom.ext fun b => DFunLike.congr_fun red b⟩

theorem etale_ring (h : lifts f) (hr : (algebraMap k R).FiniteType)
    (hb : (algebraMap k B).FinitePresentation) : f.toRingHom.Etale := by
  have fin : f.toRingHom.FinitePresentation :=
    RingHom.FinitePresentation.of_comp_finiteType (algebraMap k R)
      (by rw [show f.toRingHom.comp (algebraMap k R) = algebraMap k B from
        RingHom.ext f.commutes]; exact hb) hr
  let := f.toAlgebra
  exact Algebra.Etale.mk (formally_etale f h) fin

end
end ACSP.Inversion.SquareZero
