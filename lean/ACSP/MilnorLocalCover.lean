import ACSP.MilnorIntegral

/-! # Local K₂ cocycles on the finite adelic factors -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]

open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles TwoLines
open Kernel Kubota Filter Topology TopologicalSpace
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
variable {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {R E : Type} [Group R] [Group E]

/-- A normalized K₂-valued multiplication law in local sections.
No topology on K₂ is required. -/
structure LocalFamily (M : LocalGroups (HeightOneSpectrum (𝓞 F))) where
  c : ∀ v : HeightOneSpectrum (𝓞 F), M.G v × M.G v → KTwo (v.adicCompletion F)
  left : ∀ v x, c v (1,x) = 0
  right : ∀ v x, c v (x,1) = 0
  assoc : ∀ v x y z, c v (x,y) + c v (x*y,z) = c v (y,z) + c v (x,y*z)
  regular : ∀ v, localSymbols (c v)
  integral : ∀ᶠ v in cofinite, ∀ x ∈ M.K v, ∀ y ∈ M.K v, c v (x,y) ∈ integralSymbols v

variable (P : LocalFamily M) (sc : ∀ v, SecondCountableTopology (M.G v))

def LocalFamily.atPlace (v : Pl) [SecondCountableTopology (M.G v)] :
    measurableCocycles (M.G v) := by
  let _ : MeasurableSpace (M.G v) := borel _
  have : BorelSpace (M.G v) := ⟨rfl⟩
  refine ⟨fun p => hilbert (Kᵥ v) (P.c v p),
    (continuous_symbol_eval (P.regular v)).measurable,?_,?_,?_,0,?_⟩
  · intro x; simp [P.left]
  · intro x; simp [P.right]
  · intro x y z; dsimp only; rw [← map_add,← map_add,P.assoc]
  simp [P.left]

def LocalFamily.push (P : LocalFamily M) (sc : ∀ v, SecondCountableTopology (M.G v)) : LocalDouble M where
  c v := @LocalFamily.atPlace F _ _ M P v (sc v)
  two v x y := hilbert_two (P.c v (x,y))
  integral := by
    filter_upwards [P.integral,integral_kernel (F := F)] with v h k
    exact fun x hx y hy => k (h x hx y hy)

theorem LocalFamily.push_value (v : Pl) (x y : M.G v) :
    ((P.push sc).c v).val (x,y) = hilbert (Kᵥ v) (P.c v (x,y)) := rfl

end
end ACSP.Milnor
