import ACSP.QuadraticCoordinates
import ACSP.BlockSurface
import ACSP.AdeleLinear

/-!
# Coordinates on the adelic matrices of the unitary group

Use scalar entries of the two by two blocks of the matrix and
its inverse. Keep the multiplier separately.
-/
namespace ACSP.Picard.Sim.Away
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain
open Arithmetic AmbientPlane.LocalActions Shear
open scoped Matrix NumberField.AdeleRing
noncomputable section
attribute [local instance] hausdorff disconnected_space
variable {F : Type} [Field F] [NumberField F]
local notation "A" => 𝔸ᶠ[F]

def readBlock (x : GL (Fin 3) (Block F)) (b : Bool) (p : Position) : 𝔸ᶠ[F] :=
  (oriented x b).val p.1 p.2.1 p.2.2.1 p.2.2.2

theorem readBlock_closed : IsClosedEmbedding (readBlock (F := F)) := by
  let read := fun (m : Bool → Position → 𝔸ᶠ[F]) b =>
    Matrix.of fun i j : Fin 3 => Matrix.of fun k l : Fin 2 => m b (i,j,k,l)
  have ct (b : Bool) : Continuous fun m => read m b :=
    continuous_matrix fun i j => continuous_matrix fun k l =>
      continuous_apply_apply b (i,j,k,l)
  have c : Continuous (readBlock (F := F)) := by
    apply continuous_pi
    intro b
    apply continuous_pi
    intro p
    exact (((Units.continuous_val.comp (oriented_continuous b)).matrix_elem p.1 p.2.1).matrix_elem
      p.2.2.1 p.2.2.2)
  exact closed_of_recovery c
    ((ct false).prodMk (MulOpposite.continuous_op.comp (ct true))) Units.isClosedEmbedding_embedProduct

def record (x : Space F) : 𝔸ᶠ[ℚ]ˣ × (Bool → Position → 𝔸ᶠ[F]) := (x.1,readBlock x.2)

theorem record_closed : IsClosedEmbedding (record (F := F)) :=
  IsClosedEmbedding.id.prodMap readBlock_closed

variable {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (t : ℕ)
local notation "E" => QuadraticAlgebra F B.a 0

theorem one_entry (p : Position) :
    (1 : Mat (Block F)) p.1 p.2.1 p.2.2.1 p.2.2.2 =
      algebraMap F 𝔸ᶠ[F] (positions B 1 p) := by
  rcases p with ⟨i,j,k,l⟩
  simp only [positions,Units.val_one,Matrix.one_apply]
  by_cases h : i = j <;> simp [h,Matrix.one_apply]

theorem record_points (x : GL (Fin 3) E) (b : Bool) (p : Position) :
    readBlock (blocks t B.a x) b p =
      awayValue t (positions B (oriented x b) p) (positions B 1 p) := by
  have e : oriented (blocks t B.a x) b = blocks t B.a (oriented x b) := by
    cases b
    · rfl
    exact (map_inv _ _).symm
  rw [readBlock,e,entry,one_entry B p]
  rfl

end
end ACSP.Picard.Sim.Away
