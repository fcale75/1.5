import ACSP.PELHodgeOrbit

/-! # Topology of the real conjugacy class in the faithful representation -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
open NumberField Hermitian.QuaternionModel Inversion.Index Module
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance conjugacyField : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local instance conjugacyTop : TopologicalSpace (T) := moduleTopology ℝ (T)
local instance conjugacyModule : IsModuleTopology ℝ (T) := ⟨rfl⟩
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))
open QuasiSplit
variable (σ : F →+* ℝ) (neg : σ (d 0).val < 0) (pos : ∀ i, i ≠ 0 → 0 < σ (d i).val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val)

def hodgeFunction (M : RealStructures a d) (z : ℂˣ) : (T) → (T) :=
  (pelAction ℝ a d (hodgeHom d M z)).2

def realClass (L : RealStructures a d) : Set (ℂˣ → (T) → (T)) :=
  {f | ∃ g : groupOver ℝ a d, ∀ (z : ℂˣ) (x : T),
    f z x = (pelAction ℝ a d (g * hodgeHom d L z * g⁻¹)).2 x}

include ha neg pos other in
theorem range_hodgeFunction (L : RealStructures a d) :
    Set.range (hodgeFunction (a := a) d) = realClass d L := by
  have orb := hodge_orbit ha d σ neg pos other L
  ext f
  constructor
  · rintro ⟨M,rfl⟩
    have h : hodgeHom d M ∈ Set.range (hodgeHom (a := a) d) := ⟨M,rfl⟩
    rw [orb] at h
    obtain ⟨g,hg⟩ := h
    exact ⟨g,fun z x => by rw [hodgeFunction,hg]⟩
  rintro ⟨g,hg⟩
  let b := (MulAut.conj g).toMonoidHom.comp (hodgeHom d L)
  have hb : b ∈ Set.range (hodgeHom (a := a) d) := by
    rw [orb]
    exact ⟨g,fun _ => rfl⟩
  obtain ⟨M,hM⟩ := hb
  exact ⟨M,funext fun z => funext fun x => by rw [hodgeFunction,hM,hg]; rfl⟩

omit [IsTotallyReal F] in
theorem hodgeFunction_continuous : Continuous (hodgeFunction (a := a) d) := by
  let := IsModuleTopology.isTopologicalAddGroup ℝ (T)
  apply continuous_pi
  intro z
  apply continuous_pi
  intro x
  simp only [hodgeFunction,hodge_action]
  have h : Continuous (fun L : RealStructures a d => L.val x) :=
    (continuous_apply x).comp continuous_subtype_val
  exact (continuous_const (y := z.val.re • x)).add ((continuous_const (y := z.val.im)).smul h)

omit [IsTotallyReal F] in
theorem hodgeFunction_embedding : Topology.IsEmbedding (hodgeFunction (a := a) d) := by
  let r : (ℂˣ → (T) → (T)) → (T) → (T) := fun f => f imaginaryUnit
  have eq : r ∘ hodgeFunction (a := a) d = Subtype.val := by
    funext L x
    exact hodge_at_i d L x
  apply Topology.IsEmbedding.of_comp (hodgeFunction_continuous d) (show Continuous r from continuous_apply _)
  rw [eq]
  exact Topology.IsEmbedding.subtypeVal

end
end ACSP.Picard.Sim.PEL

