import ACSP.QuadraticBlockCentralizer

/-! # The block equation and the Hermitian similitude equation -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] (a : R)
local notation "Q" => QuadraticAlgebra R a 0
local notation "M" => Matrix (Fin 2) (Fin 2) R
local notation "B" => Mat (Matrix (Fin 2) (Fin 2) R)
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra R a 0)

def extend (i : R →+* S) : (Q) →+* QuadraticAlgebra S (i a) 0 where
  toFun z := ⟨i z.re,i z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp

theorem extend_block (i : R →+* S) (z : Q) :
    block (i a) (extend a i z) = i.mapMatrix (block a z) := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [block,extend]

theorem extend_delta (i : R →+* S) :
    i.mapMatrix.mapMatrix (deltaMatrix a) = deltaMatrix (i a) := by
  have e : extend a i δ = QuadraticAlgebra.omega := by ext <;> simp [extend]
  have d (T : Type) [CommRing T] (b : T) :
      deltaMatrix b = Matrix.scalar (Fin 3) (block b QuadraticAlgebra.omega) := by
    ext j k
    by_cases h : j = k <;> simp [deltaMatrix,h]
  rw [d,d]
  apply Matrix.ext
  intro j k
  by_cases h : j = k
  · subst k
    simpa using (extend_block a i δ).symm.trans (congrArg (block (i a)) e)
  simp [h]

theorem block_star (z : Q) :
    Pairing.adj (block a z) = block a (star z) := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [Pairing.adj,block,adjugate_fin_two]

theorem block_scale (z : R) (H : Mat (Q)) :
    (block a).mapMatrix (algebraMap R (Q) z • H) = z • (block a).mapMatrix H := by
  have h : block a (algebraMap R (Q) z) = z • (1 : M) := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [block]
  apply Matrix.ext
  intro i j
  change block a (algebraMap R (Q) z * H i j) = z • block a (H i j)
  rw [map_mul,h,Matrix.smul_mul,one_mul]

def similitude (H : Mat (Q)) (m : R) (X : GL (Fin 3) (Q)) : Prop :=
  X.valᵀ * H * (starRingEnd (Q)).mapMatrix X.val = algebraMap R (Q) m • H

theorem block_similitude (H : Mat (Q)) (m : R) (X : GL (Fin 3) (Q)) :
    Pairing.dual (onGL a X).val * (block a).mapMatrix Hᵀ * (onGL a X).val =
      m • (block a).mapMatrix Hᵀ ↔ similitude a H m X := by
  have adj : Pairing.dual (onGL a X).val =
      (block a).mapMatrix ((starRingEnd (Q)).mapMatrix X.val)ᵀ :=
    Matrix.ext fun i j => block_star a (X.val j i)
  have inj : Function.Injective ((block a).mapMatrix (m := Fin 3)) :=
    Matrix.map_injective (block_injective a)
  symm
  rw [similitude,← transpose_injective.eq_iff,transpose_mul,transpose_mul,transpose_transpose,
    transpose_smul,← mul_assoc,← inj.eq_iff,map_mul,map_mul,block_scale,adj]
  rfl

end
end ACSP.Picard.Sim.Away.Quadratic
