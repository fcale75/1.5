import ACSP.BlockPairing
import ACSP.RationalSimilitudes

/-!
# Passing the rational similitude identity to the block representation

Transposing the defining equality places the conjugation on the
first factor, so the matrix of the form in the new equation is
the transpose of the original one.
-/
namespace ACSP.Picard.Sim.Away
open Matrix Shear
open scoped Matrix
noncomputable section
namespace Pairing
variable {F R : Type} [Field F] [CommRing R] {a : F}
local notation "E" => QuadraticAlgebra F a 0
local notation "M" => Matrix (Fin 2) (Fin 2) R

def embed (i : F →+* R) (a : F) : QuadraticAlgebra F a 0 →+* Matrix (Fin 2) (Fin 2) R :=
  i.mapMatrix.comp (regular a)

variable (i : F →+* R)

theorem adj_embed (z : E) : adj (embed i a z) = embed i a (star z) := by
  change (i.mapMatrix (regular a z)).adjugate = i.mapMatrix (regular a (star z))
  rw [← RingHom.map_adjugate]
  apply congrArg i.mapMatrix
  ext k l
  fin_cases k <;> fin_cases l <;> simp [regular,adjugate_fin_two]

theorem dual_embed (X : Mat E) :
    dual ((embed i a).mapMatrix X) =
      (embed i a).mapMatrix ((starRingEnd E).mapMatrix X)ᵀ := by
  exact Matrix.ext fun k l => adj_embed i (X l k)

theorem scalar_embed (x : F) (H : Mat E) :
    (embed i a).mapMatrix (algebraMap F E x • H) =
      i x • (embed i a).mapMatrix H := by
  apply Matrix.ext
  intro j l
  change embed i a (algebraMap F E x * H j l) = i x • embed i a (H j l)
  have eq : embed i a (algebraMap F E x) = i x • (1 : M) := by
    ext m n
    fin_cases m <;> fin_cases n <;> simp [embed,regular]
  rw [map_mul,eq,Matrix.smul_mul,one_mul]

variable [Algebra ℚ F] [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]

theorem rational {H : Mat E} (g : GU H) :
    let f := (embed i a).mapMatrix (m := Fin 3)
    let X := f g.val.2.val
    Commute X (f (Matrix.scalar _ QuadraticAlgebra.omega)) ∧
      dual X * f Hᵀ * X = i (algebraMap ℚ F g.val.1.val) • f Hᵀ := by
  refine ⟨(Matrix.scalar_commute _ (fun y => Commute.all _ y) g.val.2.val).symm.map _,?_⟩
  have h : preservesUpTo H g.val := g.property
  unfold preservesUpTo at h
  have e := congrArg Matrix.transpose h
  rw [transpose_mul,transpose_mul,transpose_transpose,transpose_smul,
    IsScalarTower.algebraMap_apply ℚ F E,← Matrix.mul_assoc] at e
  rw [dual_embed,← map_mul,← map_mul,e,scalar_embed]

end Pairing

end
end ACSP.Picard.Sim.Away
