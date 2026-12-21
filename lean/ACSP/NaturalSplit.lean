import ACSP.SimilitudeBaseChange

/-! # Naturality of the product decomposition of the unitary group -/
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

def pushProduct (J : Type) : Sˣ × (J → (L)) →* S'ˣ × (J → GL (Fin 3) S') where
  toFun x := (Units.map f.toRingHom.toMonoidHom x.1,
    fun i => GeneralLinearGroup.map f.toRingHom (x.2 i))
  map_one' := Prod.ext (map_one (Units.map f.toRingHom.toMonoidHom))
    (funext fun _ => map_one (GeneralLinearGroup.map f.toRingHom))
  map_mul' x y := Prod.ext (map_mul (Units.map f.toRingHom.toMonoidHom) x.1 y.1)
    (funext fun i => map_mul (GeneralLinearGroup.map f.toRingHom) (x.2 i) (y.2 i))

theorem splitOver_natural (count : C) (s : (I) → (T)) (hs : Section s) (x : groupOver S a d) :
    splitOver S' d count s hs (pushGroup d f a x) =
      pushProduct f (I) (splitOver S d count s hs x) := by
  refine Prod.ext rfl (funext fun i => Units.ext (Matrix.ext fun j k => ?_))
  exact at_natural count (s i) f (x.val.2.val j k)

end
end ACSP.Picard.Sim.Geometric
