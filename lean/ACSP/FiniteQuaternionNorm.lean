import ACSP.LocalDivisionNorm
import ACSP.QuaternionDichotomy
import ACSP.QuaternionFromBinary

/-! # The local reduced norm theorem at all finite places -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open QuadraticForms
open scoped Quaternion

def standard {L : Type} [Field L] (a b : L) : QuaternionModel L ℍ[L,a,b] where
  a := a
  b := b
  equiv := AlgEquiv.refl
  conj _ := rfl

theorem split_norm {L : Type} [Field L] [CharZero L] {a b : L} (nb : b ≠ 0) (t : L)
    {u v : L} (h : u^2-a*v^2 = b) : Four 1 (-a) (-b) (a*b) t := by
  let x := (t/b+1)/2
  let z := (t/b-1)/2
  refine ⟨u*x,v*x,z,0,?_⟩
  calc
    _ = b*(x^2-z^2) := by linear_combination x^2*h
    _ = t := by unfold x z; field_simp; ring

open NumberField IsDedekindDomain HeightOneSpectrum
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

theorem finite_norm {a b t : K} (na : a ≠ 0) (nb : b ≠ 0) (nt : t ≠ 0) :
    Four 1 (-a) (-b) (a*b) t := by
  rcases Arithmetic.BinarySplit.norm_or_division (standard a b) na with ⟨x,y,h⟩|div
  · exact split_norm nb t (u := x) (v := y) h
  let : IsDomain ℍ[K,a,b] := NoZeroDivisors.to_isDomain _
  let := divisionRingOfFiniteDimensional (K) ℍ[K,a,b]
  obtain ⟨q,hq⟩ := division_norm v (standard a b) t nt
  rw [QuaternionModel.nrd_formula] at hq
  refine ⟨q.re,q.imI,q.imJ,q.imK,?_⟩
  rw [one_mul,← neg_mul_neg a b]
  exact hq

theorem local_norms (F : Type) [Field F] [NumberField F] : LocalNorms F :=
  fun w _ _ _ na nb nt => finite_norm w na nb nt

theorem norms_from_binary {P : FiniteIdeles.FrobeniusPlaces F} (cft : FiniteIdeles.ClassFieldTheory P)
    (binary : BinaryPrinciple F) : PositiveNorms F :=
  positive_norms cft binary (local_norms F)

end
end ACSP.LocalQuaternion

