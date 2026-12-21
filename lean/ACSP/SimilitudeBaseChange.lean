import ACSP.SplitOverAlgebra

/-! # Changing coefficients in the unitary similitude functor -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "C" => Fintype.card (T) = Module.finrank ℚ E
local notation "B" => K ⊗[ℚ] (QuadraticAlgebra F a 0)
variable (S : Type) [CommRing S] [Algebra K S] [Algebra ℚ S] [IsScalarTower ℚ K S]
local notation "R" => S ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "L" => GL (Fin 3) S
local notation "U" => GL (Fin 3) (R)
variable (d : Fin 3 → Fˣ)
variable {S} {S' : Type} [CommRing S'] [Algebra K S'] [Algebra ℚ S'] [IsScalarTower ℚ K S']
variable (f : S →ₐ[K] S')

def onTensor (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] :
    S ⊗[ℚ] (QuadraticAlgebra F a 0) →+* S' ⊗[ℚ] (QuadraticAlgebra F a 0) :=
  (Algebra.TensorProduct.map (f.restrictScalars ℚ)
    (AlgHom.id ℚ (QuadraticAlgebra F a 0))).toRingHom

theorem onTensor_tmul (x : S) (y : E) :
    onTensor f a (x ⊗ₜ[ℚ] y) = f x ⊗ₜ[ℚ] y := rfl

theorem onTensor_star (x : R) :
    onTensor f a (starOver a S x) = starOver a S' (onTensor f a x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y => rfl

theorem onTensor_matrix (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] :
    (onTensor f a).mapMatrix (matrixOver a d S) = matrixOver a d S' := by
  apply Matrix.ext
  intro i j
  change onTensor f a ((1:S) ⊗ₜ[ℚ] diagonalForm a d i j) =
    (1:S') ⊗ₜ[ℚ] diagonalForm a d i j
  rw [onTensor_tmul,map_one]

def mapTensor (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] :=
  GeneralLinearGroup.map («R» := S ⊗[ℚ] (QuadraticAlgebra F a 0))
    (S := S' ⊗[ℚ] (QuadraticAlgebra F a 0)) (n := Fin 3) (onTensor f a)

theorem equation_map (m : Sˣ) (X : U) (h : algebraEquation S d m X) :
    algebraEquation S' d (Units.map f.toRingHom.toMonoidHom m)
      (mapTensor f a X) := by
  let u := onTensor f a
  unfold algebraEquation at h
  have eq := congrArg u.mapMatrix h
  have c : u.mapMatrix ((starOver a S).toRingHom.mapMatrix X.val) =
      (starOver a S').toRingHom.mapMatrix (u.mapMatrix X.val) :=
    Matrix.ext fun _ _ => onTensor_star f _
  have t : u.mapMatrix X.valᵀ = (u.mapMatrix X.val)ᵀ := rfl
  have sm : u.mapMatrix ((m.val ⊗ₜ[ℚ] (1:E)) • matrixOver a d S) =
      (f m.val ⊗ₜ[ℚ] (1:E)) • u.mapMatrix (matrixOver a d S) := by
    apply Matrix.ext
    intro i j
    exact map_mul u (m.val ⊗ₜ[ℚ] (1:E)) (matrixOver a d S i j)
  rw [map_mul,map_mul,c,t,sm,show u.mapMatrix (matrixOver a d S) = _ from
    onTensor_matrix d f a] at eq
  exact eq

def pushGroup (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] :
    groupOver S a d →* groupOver S' a d where
  toFun x := ⟨(Units.map f.toRingHom.toMonoidHom x.val.1,
    mapTensor f a x.val.2),equation_map d f x.val.1 x.val.2 x.property⟩
  map_one' := Subtype.ext (Prod.ext (map_one (Units.map f.toRingHom.toMonoidHom))
    (map_one (mapTensor f a)))
  map_mul' x y := Subtype.ext (Prod.ext (map_mul (Units.map f.toRingHom.toMonoidHom) x.val.1 y.val.1)
    (map_mul (mapTensor f a) x.val.2 y.val.2))

end
end ACSP.Picard.Sim.Geometric
