import ACSP.QuadraticSubfield
import ACSP.QuaternionLevi

/-!
# Compatibility with the rational quadratic subfield

After extending the four quaternion coordinates independently, an
element x + i y of the rational subfield acts on the diagonal with
entries x + r y and x - r y. Conjugation exchanges them.
-/
namespace ACSP.Hermitian.QuaternionModel
open QuaternionAlgebra SplitUnitary
open scoped Quaternion
noncomputable section

variable {F P D : Type*} [Field F] [Field P] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (σ : F →+* P)

abbrev Local := ℍ[P,σ B.a,σ B.b]

def localModel : QuaternionModel P (B.Local σ) where
  a := σ B.a
  b := σ B.b
  equiv := AlgEquiv.refl
  conj _ := rfl

def mapCoefficients : ℍ[F,B.a,B.b] →+* B.Local σ where
  toFun x := ⟨σ x.re,σ x.imI,σ x.imJ,σ x.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_add' x y := by ext <;> simp

def toLocal : D →+* B.Local σ :=
  (B.mapCoefficients σ).comp B.equiv.toAlgHom.toRingHom

theorem local_star (x : D) : B.toLocal σ (star x) = star (B.toLocal σ x) := by
  change B.mapCoefficients σ (B.equiv (star x)) = star (B.mapCoefficients σ (B.equiv x))
  rw [B.conj]
  ext <;> simp [mapCoefficients]

theorem local_vector (x : Fin 4 → F) :
    B.toLocal σ (B.vector x) = (B.localModel σ).vector (fun i => σ (x i)) := by
  change B.mapCoefficients σ (B.equiv (B.equiv.symm _)) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

variable {r : P} (root : r^2 = σ B.a)

def extendQuad (h : r^2 = σ B.a) : QuadraticAlgebra F B.a 0 →+* P × P where
  toFun x := (σ x.re + r*σ x.im,σ x.re - r*σ x.im)
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by ext <;> simp <;> ring
  map_mul' x y := by ext <;> simp [← h] <;> ring

theorem extend_conj (x : QuadraticAlgebra F B.a 0) :
    B.extendQuad σ root (star x) = (B.extendQuad σ root x).swap := by
  ext <;> simp [extendQuad]
  ring

variable [NeZero (2 : P)] (nr : r ≠ 0) (nb : σ B.b ≠ 0)

theorem local_diagonal (x : QuadraticAlgebra F B.a 0) :
    B.toLocal σ (B.quad x) = diagonalEmbedding
      (quaternionSplitting (B.localModel σ) root nr nb) (B.extendQuad σ root x) := by
  let e := quaternionSplitting (B.localModel σ) root nr nb
  apply e.injective
  rw [diagonalEmbedding_apply]
  change realization r (B.mapCoefficients σ (B.equiv (B.quad x))) = _
  rw [quad_apply]
  simp [realization,mapCoefficients,extendQuad,diagonalPair]

end
end ACSP.Hermitian.QuaternionModel
