import ACSP.SplitPELTopology

/-! # One splitting for the algebraic group, local topology and integral levels -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
variable {t : ℕ} [Fact t.Prime]
local notation "I" => F →ₐ[ℚ] ℚ_[t]
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] ℚ_[t]
local notation "J" => (QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]) × Fin 3
local notation "V" => ((QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]) × Fin 3) → ℚ_[t]
variable (d : Fin 3 → Fˣ)
open scoped Classical
variable (s : (F →ₐ[ℚ] ℚ_[t]) → (QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]))
local notation "k" => ℚ_[t]
local notation "D" => ℚ_[t] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "M" => ℚ_[t] ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local notation "N" => Fintype.card (T) = Module.finrank ℚ E

local notation "U" => Fin 3 → 𝓞 (QuadraticAlgebra F a 0)

def IntegralSplitting (split : SplitAt E t) (τ : (I) → E →+* k)
    (φ : groupOver k a d ≃ₜ* GroupAt k (I)) : Prop :=
  ∃ e : ∀ (A : Type) [CommRing A] [Algebra k A] [Algebra ℚ A] [IsScalarTower ℚ k A],
      groupOver A a d ≃* Aˣ × ((I) → GL (Fin 3) A),
    e k = φ.toMulEquiv ∧
    (∀ (A B' : Type) [CommRing A] [CommRing B'] [Algebra k A] [Algebra k B']
        [Algebra ℚ A] [Algebra ℚ B'] [IsScalarTower ℚ k A] [IsScalarTower ℚ k B']
        (f : A →ₐ[k] B') (x : groupOver A a d),
      e B' (pushGroup d f a x) = pushProduct f (I) (e A x)) ∧
    (∀ (A : Type) [CommRing A] [Algebra k A] [Algebra ℚ A] [IsScalarTower ℚ k A]
        (x : groupOver A a d), (e A x).1 = x.val.1) ∧
    (∀ x : GU (diagonalForm a d), ∃ h : extendPair k x.val ∈ groupOver k a d,
      e k ⟨extendPair k x.val,h⟩ = atSplit τ (fun _ => 1) x.val) ∧
  (∀ (c : ℤ_[t]) (y : 𝓞 E), split.extendOrder (c ⊗ₜ[ℤ] y) =
    (c : ℚ_[t]) ⊗ₜ[ℚ] (algebraMap (𝓞 E) E y)) ∧
  Function.Injective split.extendOrder ∧
  (∀ x : D, x ∈ Set.range split.extendOrder ↔ IsIntegral ℤ_[t] x) ∧
  ∃ c : Fin 3 → E, Function.Injective (latticeMap c) ∧
    Submodule.span ℚ (Set.range (globalVector c)) = ⊤ ∧
    (∀ u v : U, ∃ z : ℤ, PEL.pairing δ (diagonalForm a d) (globalVector c u) (globalVector c v) = z) ∧
    (∀ x : M, x ∈ completedSpan c t ↔ ∀ y ∈ completedSpan c t,
        (PEL.pairing δ (diagonalForm a d)).baseChange k x y ∈ PadicInt.subring t) ∧
    (∀ u : D, IsIntegral ℤ_[t] u → ∀ x ∈ completedSpan c t,
      scalarAction a k u * x ∈ completedSpan c t) ∧
    ∀ q (g : groupOver k a d), e k g ∈ fullLevel t (I) q ↔
      ∀ x ∈ completedSpan c t, ∃ y ∈ completedSpan c t,
        (pelAction k a d g).2 x - x = (t:k)^(2*q+2) • y

theorem integral_splitting (split : SplitAt E t) (τ : (I) → E →+* k)
    (ex : ∀ i (x : F), τ i (algebraMap F E x) = i x) :
    ∃ φ, IntegralSplitting d split τ φ := by
  let r := fun i => (τ i).toRatAlgHom
  have hs : Section r := fun i => AlgHom.ext (ex i)
  choose c int h using rational_scale d r hs split
  have nz := adapted_ne d r c split h
  refine ⟨splitPEL d r split.count hs,fun A _ _ _ _ => splitOver A d split.count r hs,rfl,?_,?_,?_,
    split.extendOrder_tmul,split.extendOrder_injective,split.extendOrder_range,c,
    latticeMap_injective c nz,globalVector_span c nz,globalPairing_integral d c int,?_,?_,?_⟩
  · intro A B' _ _ _ _ _ _ _ _ f x
    exact splitOver_natural d f split.count r hs x
  · intro A _ _ _ _ x
    rfl
  · intro x
    refine ⟨groupOver_field d split.count x,?_⟩
    rw [splitOver_rational]
    refine Prod.ext rfl (funext fun i => ?_)
    change GeneralLinearGroup.map (τ i) x.val.2 =
      MulAut.conj (1 : GL (Fin 3) k) (GeneralLinearGroup.map (τ i) x.val.2)
    rw [MulAut.conj_apply,one_mul,inv_one,mul_one]
  · rw [completedSpan_eq d r c split h]
    exact goodBasis_selfDual d r split.count hs
  · rw [completedSpan_eq d r c split h]
    exact goodBasis_integral d r split.count
  intro q g
  rw [completedSpan_eq d r c split h]
  exact pel_level_iff d r split.count hs g q

end
end ACSP.Picard.Sim.Geometric

