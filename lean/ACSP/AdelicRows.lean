import ACSP.AdelicLinear
import ACSP.PlaneRows

/-! # Adelic extensions of entries of column isometries -/
namespace ACSP.Cayley.Double
open Matrix Arithmetic Arithmetic.Adelic Hermitian Hermitian.QuaternionModel NumberField
open Arithmetic.AmbientPlane.LocalActions
open scoped Matrix NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (d : Fˣ)
local notation "H" => gram (D := D) (d : F)
local notation "G" => isometries H
local notation "r" => MulEquiv.symm (columnEquiv B d)
local notation "δ" => MonoidHom.comp (FiniteIsometries.diagonal B (rowWeights d)) (MulEquiv.toMonoidHom r)

theorem raw (b : Bool) (i j : Fin 3) :
    Extends δ (fun g : G => (oriented ((r) g) b).val (Pi.basisFun D (Fin 3) i) j) := by
  let T := FiniteIsometries.factors B (rowWeights d)
  let s := FiniteIsometries.standard B (rowWeights d)
  let Q := T.actions s
  let std := T.plane_standard s
  apply Extends.basis ((Pi.basisFun F (Fin 4)).map B.vector)
  intro l
  let h := (b,i,j,l)
  refine ⟨fun x => Q.adelicEntries std x h,
    (continuous_apply h).comp (Q.adelicEntries_closed std).continuous,?_,?_⟩
  · intro g
    exact Q.adelicEntries_diagonal std ((r) g) b (i,j,l)
  intro v x y e
  exact congrArg (fun z => Q.entries v z h) e

def conjugationMap : D →ₗ[F] D where
  toFun := star
  map_add' := star_add
  map_smul' a x := by
    simp only [Algebra.smul_def,star_mul,B.star_scalar,RingHom.id_apply]
    exact (Algebra.commutes a (star x)).symm

def rev (i : Fin 3) : Fin 3 := ![2,1,0] i

omit [StarRing D] in
theorem rev_apply (i : Fin 3) (x : Col D) : reverseRows D x i = x (rev i) := by
  fin_cases i <;> rfl

omit [StarRing D] in
theorem rev_basis (i : Fin 3) :
    reverseRows D (Pi.basisFun D (Fin 3) (rev i)) = Pi.single i 1 := by
  funext j
  rw [rev_apply]
  fin_cases i <;> fin_cases j <;> simp [rev,Pi.basisFun_apply]

omit [NumberField F] in
theorem row_entry (g : G) (i j : Fin 3) :
    star (g.val.val i j) = ((r) g).val (Pi.basisFun D (Fin 3) (rev j)) (rev i) := by
  have e := columnEquiv_apply B d ((r) g) (Pi.basisFun D (Fin 3) (rev j))
  rw [MulEquiv.apply_symm_apply,rev_basis] at e
  have h := congrFun e i
  rw [rev_apply] at h
  simpa [rowAction,Matrix.single_vecMul] using h

theorem column_matrix (b : Bool) :
    Extends δ (fun g : G => (oriented g b).val.val) := by
  apply Extends.matrices
  intro i j
  have h := (raw B d b (rev j) (rev i)).linear (conjugationMap B)
  have eq (g : G) : conjugationMap B
      ((oriented ((r) g) b).val (Pi.basisFun D (Fin 3) (rev j)) (rev i)) =
        (oriented g b).val.val i j := by
    have s : oriented ((r) g) b = (r) (oriented g b) := by
      cases b
      · rfl
      exact (map_inv _ _).symm
    rw [s,← row_entry]
    exact star_star _
  simp only [eq] at h
  exact h

end
end ACSP.Cayley.Double
