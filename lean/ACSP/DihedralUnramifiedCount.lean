import Mathlib.RingTheory.Etale.Field
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Geometric points of a finite unramified algebra over an algebraically closed field -/
namespace ACSP.Arithmetic.Dihedral
noncomputable section
variable (k R : Type) [Field k] [CommRing R] [Algebra k R]
    [FiniteDimensional k R] [IsAlgClosed k] [Algebra.FormallyUnramified k R]

theorem unramified_count : Nat.card (R →ₐ[k] k) = Module.finrank k R := by
  classical
  have := Algebra.FormallyEtale.of_formallyUnramified_of_field k R
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed k R
  let f := fun i : PrimeSpectrum R => (Pi.evalAlgHom k (fun _ : PrimeSpectrum R => k) i).comp
    e.toAlgHom
  have inj : Function.Injective f := by
    intro i j eq
    have h := DFunLike.congr_fun eq (e.symm (Pi.single i 1))
    change e (e.symm _) i = e (e.symm _) j at h
    by_contra bad
    simp [Ne.symm bad] at h
  have : Finite (PrimeSpectrum R) := Finite.of_injective f inj
  let _ := Fintype.ofFinite (PrimeSpectrum R)
  apply le_antisymm (card_algHom_le_finrank k R k)
  rw [e.toLinearEquiv.finrank_eq,Module.finrank_pi,Fintype.card_eq_nat_card]
  exact Nat.card_le_card_of_injective _ inj

end
end ACSP.Arithmetic.Dihedral
