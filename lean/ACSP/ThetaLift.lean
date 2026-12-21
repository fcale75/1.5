import ACSP.HamiltonCurve
import Mathlib.RingTheory.PicardGroup
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Triviality of the line of lifts at the universal point

Over an algebraically closed field every maximal ideal of a finite
algebra is the kernel of a rational point. The absence of nonzero
2-power torsion therefore makes the coordinate algebra of the
polarization kernel local. An invertible module over it is free.
-/
namespace ACSP.Inversion
open Module
noncomputable section
variable {k R : Type} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    [FiniteDimensional k R]

theorem maximal_of_point (k : Type) [Field k] [IsAlgClosed k] [Algebra k R]
    [FiniteDimensional k R] (I : Ideal R) (h : I.IsMaximal) :
    ∃ p : R →ₐ[k] k, ∀ x, p x = 0 ↔ x ∈ I := by
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  let ι : (R ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨ι.comp (Ideal.Quotient.mkₐ k I),fun x => ?_⟩
  rw [AlgHom.comp_apply,map_eq_zero_iff ι ι.injective,Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq_zero_iff_mem

variable [Nontrivial R]

theorem local_of_single_point (only : Subsingleton (R →ₐ[k] k)) : IsLocalRing R := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  obtain ⟨p,hp⟩ := maximal_of_point k I hI
  refine IsLocalRing.of_unique_max_ideal ⟨I,hI,?_⟩
  intro J hJ
  obtain ⟨q,hq⟩ := maximal_of_point k J hJ
  ext x
  rw [← hp,← hq,only.elim p q]

namespace HamiltonCurve.OddIsogeny
variable [CharP k 2] {A I : Type} [AddCommGroup A]

theorem kernel_line (q : OddIsogeny k I A) (c : ℕ)
    (ι : (R →ₐ[k] k) ↪ A) (killed : ∀ p, (2^c : ℕ) • ι p = 0)
    (L : Type) [AddCommGroup L] [Module R L] [Module.Invertible R L] :
    Nonempty (L ≃ₗ[R] R) := by
  have : IsLocalRing R := local_of_single_point (q.kernel_points c ι killed)
  exact Module.Invertible.free_iff_linearEquiv.mp inferInstance

end HamiltonCurve.OddIsogeny
end
end ACSP.Inversion
