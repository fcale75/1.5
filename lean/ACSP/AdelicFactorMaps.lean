import ACSP.FactorMaps

/-! # Wholly local changes to an adelic scalar and a matrix -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Geometric Local Topology
open scoped Matrix NumberField.AdeleRing TensorProduct Classical
noncomputable section
local notation "S" => 𝔸ᶠ[ℚ]
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
variable (t : ℕ) [Fact t.Prime]
local notation "k" => ℚ_[t]

variable {F : Type} [Field F] [NumberField F] (a : F)
    [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => 𝔸ᶠ[ℚ] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "D" => ℚ_[t] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "π" => onTensor (auxProjection t) a
set_option maxHeartbeats 1500000


def scalarFactors : FactorMaps (S) k
    (fun u : {u : P // (t : 𝓞 ℚ) ∉ u.asIdeal} => u.val.adicCompletion ℚ) where
  proj := (auxProjection t).toRingHom
  inc := auxInclude t
  away u := evalAt u.val
  left := auxProjection_include t
  zero u x := auxInclude_other t x u.val u.property
  ext x y h h' := by
    apply FiniteAdeleRing.ext
    intro u
    by_cases hu : (t : 𝓞 ℚ) ∈ u.asIdeal
    · rw [(auxPlace_iff t u).mp hu]
      exact (auxEquiv t).symm.injective h
    exact h' ⟨u,hu⟩

variable (c : AdelicBase F)

theorem localTensorEntry_ext (x y : T)
    (h : ∀ v : Pl, localTensorEntry a c v x = localTensorEntry a c v y) : x = y := by
  have e := (local_matrix_eq a c (Matrix.of (fun _ _ => x)) (Matrix.of (fun _ _ => y))).mpr
    (fun v => Matrix.ext fun _ _ => h v)
  exact congrFun (congrFun e 0) 0

def tensorFactors : FactorMaps (T) (D)
    (fun w : {v : Pl // (t : 𝓞 F) ∉ v.asIdeal} => Coeff w.val a) where
  proj := π
  inc := tensorInclude t a
  away w := localTensorEntry a c w.val
  left := projection_tensorInclude t a
  zero w := local_tensorInclude_other t a c w.val w.property
  ext x y h h' := by
    apply localTensorEntry_ext a c
    intro v
    by_cases hv : (t : 𝓞 F) ∈ v.asIdeal
    · rw [← local_tensorInclude_prime t a c v hv x,← local_tensorInclude_prime t a c v hv y,h]
    exact h' ⟨v,hv⟩

theorem scalarFactors_prime (x : (S)ˣ) (y : kˣ) (u : P) (hu : (t : 𝓞 ℚ) ∈ u.asIdeal) :
    ((scalarFactors t).units (x,y)).val u = ((auxInclude t y.val) u) := by
  rw [(auxPlace_iff t u).mp hu]
  apply (auxEquiv t).symm.injective
  exact ((scalarFactors t).units_proj x y).trans (auxProjection_include t y.val).symm

theorem tensorFactors_prime (x : GL (Fin 3) (T)) (y : GL (Fin 3) (D))
    (v : Pl) (hv : (t : 𝓞 F) ∈ v.asIdeal) (i j : Fin 3) :
    localTensorEntry a c v ((((tensorFactors t a c).matrices (Fin 3)).units (x,y)).val i j) =
      localTensorEntry a c v (tensorInclude t a (y.val i j)) := by
  rw [← local_tensorInclude_prime t a c v hv]
  exact congrArg (fun z => localTensorEntry a c v (tensorInclude t a z))
    (congrFun (congrFun (((tensorFactors t a c).matrices (Fin 3)).units_proj x y) i) j)

end
end ACSP.Picard.Sim.Away.Quadratic

