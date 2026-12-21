import ACSP.PELClassTopology

/-! # Equivariant comparison with the domain in the cohomology hypothesis -/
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
local instance orbitField : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local instance orbitTop : TopologicalSpace (T) := moduleTopology ℝ (T)
local instance orbitModule : IsModuleTopology ℝ (T) := ⟨rfl⟩
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))
open QuasiSplit
variable (σ : F →+* ℝ) (neg : σ (d 0).val < 0) (pos : ∀ i, i ≠ 0 → 0 < σ (d i).val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val)

omit [IsTotallyReal F] in
theorem class_homeomorphism (L : RealStructures a d)
    (hr : Set.range (hodgeFunction (a := a) d) = realClass d L) :
    ∃ e : RealStructures a d ≃ₜ ↥(realClass d L),
      ∀ M, (e M).val = hodgeFunction d M := by
  let f : RealStructures a d → ↥(realClass d L) :=
    fun M => ⟨hodgeFunction d M,hr ▸ Set.mem_range_self M⟩
  have emb : Topology.IsEmbedding f :=
    Topology.IsEmbedding.of_comp ((hodgeFunction_continuous d).subtype_mk _)
      continuous_subtype_val (hodgeFunction_embedding d)
  have onto : Function.Surjective f := by
    intro p
    have h : p.val ∈ Set.range (hodgeFunction (a := a) d) := hr.symm ▸ p.property
    obtain ⟨M,hM⟩ := h
    exact ⟨M,Subtype.ext hM⟩
  exact ⟨emb.toHomeomorphOfSurjective onto,fun _ => rfl⟩

def RealizesClass (L : RealStructures a d) (Y : Domain (GU (diagonalForm a d))) : Prop :=
  ∃ f : Y.D ≃ₜ ↥(realClass d L), ∀ (g : GU (diagonalForm a d)) (y : Y.D) z x,
    (f (g • y)).val z (realOperator d g x) = realOperator d g ((f y).val z x)

include ha neg pos other in
theorem realizes_class_iff (L : RealStructures a d) (Y : Domain (GU (diagonalForm a d))) :
    RealizesClass d L Y ↔ Realizes d Y := by
  obtain ⟨e,he⟩ := class_homeomorphism d L (range_hodgeFunction ha d σ neg pos other L)
  constructor
  · rintro ⟨f,hf⟩
    have at_i (p : ↥(realClass d L)) (x : T) :
        (e.symm p).val x = p.val imaginaryUnit x := by
      rw [← hodge_at_i d (e.symm p)]
      change hodgeFunction d (e.symm p) imaginaryUnit x = _
      rw [← he,e.apply_symm_apply]
    refine ⟨f.trans e.symm,fun g y x => ?_⟩
    rw [Homeomorph.trans_apply,Homeomorph.trans_apply,at_i,at_i,hf]
  rintro ⟨f,hf⟩
  refine ⟨f.trans e,fun g y z x => ?_⟩
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,he,he,hodgeFunction,hodgeFunction,
    hodge_action,hodge_action,hf,map_add,map_smul,map_smul]

include ha neg pos other in
/-- The domain condition in FixedBetti can be verified using a single
real conjugacy class, with its rational action by conjugation. -/
theorem realizes_iff_exists_class (Y : Domain (GU (diagonalForm a d))) :
    Realizes d Y ↔ ∃ L : RealStructures a d, RealizesClass d L Y := by
  obtain ⟨L⟩ := (real_isometry_orbit ha d σ neg pos other).1
  exact ⟨fun h => ⟨L,(realizes_class_iff ha d σ neg pos other L Y).mpr h⟩,
    fun ⟨M,h⟩ => (realizes_class_iff ha d σ neg pos other M Y).mp h⟩

end
end ACSP.Picard.Sim.PEL

