import ACSP.SplitPELLattice

/-! # The product order and a basis for the self-dual lattice -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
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

theorem padic_range (x : ℚ_[t]) :
    x ∈ Set.range (algebraMap ℤ_[t] ℚ_[t]) ↔ x ∈ PadicInt.subring t := by
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  intro hx
  exact ⟨⟨x,hx⟩,rfl⟩

theorem integral_product {D : Type} [Finite D] (u : D → ℚ_[t]) :
    IsIntegral ℤ_[t] u ↔ ∀ i, u i ∈ PadicInt.subring t := by
  constructor
  · intro h i
    apply (padic_range _).mp
    exact IsIntegrallyClosed.isIntegral_iff.mp
      (h.map (Pi.evalAlgHom ℤ_[t] (fun _ : D => ℚ_[t]) i))
  intro h
  let v : D → ℤ_[t] := fun i => ⟨u i,h i⟩
  let f : (D → ℤ_[t]) →ₐ[ℤ_[t]] (D → ℚ_[t]) := {
    toFun := fun w i => algebraMap ℤ_[t] ℚ_[t] (w i)
    map_one' := funext fun _ => map_one _
    map_zero' := funext fun _ => map_zero _
    map_mul' := fun x y => funext fun i => map_mul _ (x i) (y i)
    map_add' := fun x y => funext fun i => map_add _ (x i) (y i)
    commutes' := fun x => funext fun _ => by simp }
  exact (IsIntegral.of_finite ℤ_[t] v).map f

def latticeBasis : Module.Basis (J) ℚ_[t] (V) :=
  (Pi.basisFun ℚ_[t] _).map (integralCoordinates d s).symm

theorem lattice_span (x : V) :
    x ∈ Submodule.span ℤ_[t] (Set.range (latticeBasis d s)) ↔
      x ∈ splitLattice d s (PadicInt.subring t) := by
  rw [Module.Basis.mem_span_iff_repr_mem]
  apply forall_congr'
  intro z
  rw [latticeBasis,Module.Basis.map_repr,LinearEquiv.trans_apply,
    LinearEquiv.symm_symm,Pi.basisFun_repr,padic_range]

theorem lattice_integral_action (u : (T) → ℚ_[t]) (hu : IsIntegral ℤ_[t] u)
    (x : V) (hx : x ∈ Submodule.span ℤ_[t] (Set.range (latticeBasis d s))) :
    (fun z => u z.1 * x z) ∈ Submodule.span ℤ_[t] (Set.range (latticeBasis d s)) :=
  (lattice_span d s _).mpr (splitLattice_stable d s _ u ((integral_product u).mp hu)
    ((lattice_span d s x).mp hx))

theorem lattice_selfDual (hs : Section s) (x : V) :
    x ∈ Submodule.span ℤ_[t] (Set.range (latticeBasis d s)) ↔
      ∀ y ∈ Submodule.span ℤ_[t] (Set.range (latticeBasis d s)),
        localPair d x y ∈ PadicInt.subring t := by
  simp only [lattice_span]
  exact splitLattice_selfDual d s _ hs x

end
end ACSP.Picard.Sim.Geometric
