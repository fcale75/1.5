import ACSP.PELTestAction

/-! # Similitudes of the alternating form commuting with the CM field -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable (S : Type) [CommRing S] [Algebra ℚ S]
variable {F : Type} [Field F] [NumberField F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "R" => S ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "V" => Fin 3 → S ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "M" => S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local notation "U" => GL (Fin 3) (S ⊗[ℚ] (QuadraticAlgebra F a 0))
local notation "MatR" => Matrix (Fin 3) (Fin 3) (S ⊗[ℚ] (QuadraticAlgebra F a 0))
variable (d : Fin 3 → Fˣ)

def pelAction (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (d : Fin 3 → Fˣ) :
    groupOver S a d →* Sˣ × ((S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)) ≃ₗ[S]
      (S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0))) where
  toFun x := (x.val.1,testAction S a x.val.2)
  map_one' := Prod.ext rfl (map_one (testAction S a))
  map_mul' x y := Prod.ext rfl (map_mul (testAction S a) x.val.2 y.val.2)

theorem pelAction_injective : Function.Injective (pelAction S a d) := by
  intro x y h
  have e := congrArg Prod.fst h
  exact Subtype.ext (Prod.ext e
    (testAction_injective S (a := a) (congrArg Prod.snd h)))

theorem testAction_similitude (m : Sˣ) (X : U) :
    (m,X) ∈ groupOver S a d ↔ ∀ x y : M,
      (PEL.pairing δ (diagonalForm a d)).baseChange S (testAction S a X x) (testAction S a X y) =
        m.val * (PEL.pairing δ (diagonalForm a d)).baseChange S x y := by
  rw [testPair_group]
  simp only [← testPair_extension,testAction_coordinates]
  constructor
  · exact fun h x y => h _ _
  intro h u v
  obtain ⟨x,rfl⟩ := (testCoordinates S a).surjective u
  obtain ⟨y,rfl⟩ := (testCoordinates S a).surjective v
  exact h x y

theorem pelAction_range (m : Sˣ) (g : (M) ≃ₗ[S] (M)) :
    (m,g) ∈ Set.range (pelAction S a d) ↔
      (∀ (z : E) x, g (fieldAction S z x) = fieldAction S z (g x)) ∧
      ∀ x y : M, (PEL.pairing δ (diagonalForm a d)).baseChange S (g x) (g y) =
        m.val * (PEL.pairing δ (diagonalForm a d)).baseChange S x y := by
  constructor
  · rintro ⟨⟨⟨n,X⟩,h⟩,eq⟩
    change (n,testAction S a X) = (m,g) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨testAction_commutes S X,(testAction_similitude S d n X).mp h⟩
  rintro ⟨comm,h⟩
  obtain ⟨X,rfl⟩ := testAction_range S g comm
  exact ⟨⟨(m,X),(testAction_similitude S d m X).mpr h⟩,rfl⟩


end
end ACSP.Picard.Sim.Geometric
