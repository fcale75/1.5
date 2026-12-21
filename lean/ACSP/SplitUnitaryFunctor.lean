import ACSP.NaturalSplit
import ACSP.RationalSplitFunctor

/-! # The split group of the surface at the auxiliary prime

The isomorphism on test algebras is natural. On the ground field
it gives exactly the rational homomorphism used to form the tower.
-/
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

variable {t : ℕ} [Fact t.Prime]
local notation "k" => ℚ_[t]
local notation "J" => (F →ₐ[ℚ] ℚ_[t])

def SplitFunctor (τ : (J) → E →+* k) : Prop :=
  ∃ e : ∀ (A : Type) [CommRing A] [Algebra k A] [Algebra ℚ A] [IsScalarTower ℚ k A],
      groupOver A a d ≃* Aˣ × ((J) → GL (Fin 3) A),
    (∀ (A B' : Type) [CommRing A] [CommRing B'] [Algebra k A] [Algebra k B']
        [Algebra ℚ A] [Algebra ℚ B'] [IsScalarTower ℚ k A] [IsScalarTower ℚ k B']
        (f : A →ₐ[k] B') (x : groupOver A a d),
      e B' (pushGroup d f a x) = pushProduct f (J) (e A x)) ∧
    (∀ (A : Type) [CommRing A] [Algebra k A] [Algebra ℚ A] [IsScalarTower ℚ k A]
        (x : groupOver A a d), (e A x).1 = x.val.1) ∧
    (∀ x : GU (diagonalForm a d), ∃ h : extendPair k x.val ∈ groupOver k a d,
      e k ⟨extendPair k x.val,h⟩ = atSplit τ (fun _ => 1) x.val)

theorem split_functor (split : SplitAt E t) (τ : (J) → E →+* k)
    (ex : ∀ i (x : F), τ i (algebraMap F E x) = i x) : SplitFunctor d τ := by
  let s := fun i => (τ i).toRatAlgHom
  have hs : Section s := fun i => AlgHom.ext (ex i)
  refine ⟨fun A _ _ _ _ => splitOver A d split.count s hs,?_,?_,?_⟩
  · intro A B' _ _ _ _ _ _ _ _ f x
    exact splitOver_natural d f split.count s hs x
  · intro A _ _ _ _ x
    rfl
  intro x
  refine ⟨groupOver_field d split.count x,?_⟩
  rw [splitOver_rational]
  refine Prod.ext rfl (funext fun i => ?_)
  change GeneralLinearGroup.map (τ i) x.val.2 =
    MulAut.conj (1 : GL (Fin 3) k) (GeneralLinearGroup.map (τ i) x.val.2)
  rw [MulAut.conj_apply,one_mul,inv_one,mul_one]

end
end ACSP.Picard.Sim.Geometric
