import ACSP.AdelicRows
import ACSP.AlbertAction

/-! # The action on the Albert algebra has adelic coordinates -/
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

theorem column_pair (A₀ : Mat D) (v : Col D) :
    Extends δ (fun g : G => act g.val (A₀,v)) := by
  let : FiniteDimensional F D := Module.Finite.of_surjective B.vector.toLinearMap B.vector.surjective
  have a : Extends δ (fun g : G => g.val.val) := column_matrix B d false
  have b : Extends δ (fun g : G => g.val.inv) := column_matrix B d true
  let vmap : Mat D →ₗ[F] Col D :=
    { toFun := fun m => m *ᵥ v
      map_add' := fun _ _ => Matrix.add_mulVec _ _ _
      map_smul' := fun _ _ => Matrix.smul_mulVec _ _ _ }
  exact ((a.mul (Extends.const δ A₀)).mul b).pair (a.linear vmap)

variable {V : Type} [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V]
    (W : Coordinates F D V) (S : ScalarStar F V)

theorem adelic_move (p : space (weights d) S) :
    Extends δ (fun g : G => ((W.subgroup B d S g).val p).val) := by
  let encode : Mat D × Col D →ₗ[F] Mat V :=
    { toFun := W.encode (d:F)
      map_add' := W.encode_add
      map_smul' := W.encode_smul B }
  exact (column_pair B d (W.decode d p.val).1 (W.decode d p.val).2).linear encode

theorem adelic_oriented (p : space (weights d) S) (b : Bool) :
    Extends δ (fun g : G => ((oriented (W.subgroup B d S g) b).val p).val) := by
  cases b
  · exact adelic_move B d W S p
  intro l
  obtain ⟨h,ct,e,a⟩ := adelic_move B d W S p l
  refine ⟨fun x => h x⁻¹,ct.comp continuous_inv,?_,?_⟩
  · intro x
    change h ((δ) x)⁻¹ = algebraMap F 𝔸ᶠ[F] (l ((((W.subgroup B d S x)⁻¹).val p).val))
    rw [← map_inv,e]
    simp only [map_inv]
  intro v x y eq
  exact a v _ _ (congrArg Inv.inv eq)

end
end ACSP.Cayley.Double
