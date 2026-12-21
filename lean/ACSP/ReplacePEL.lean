import ACSP.AdelicFactorEquation
import ACSP.TensorAdeleTopology

/-! # Changing the local factor of a PEL similitude -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Geometric Local Topology
open scoped Matrix NumberField.AdeleRing TensorProduct Classical
noncomputable section
local notation "S" => 𝔸ᶠ[ℚ]
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
variable (t : ℕ) [Fact t.Prime]
local notation "k" => ℚ_[t]

variable {F : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => 𝔸ᶠ[ℚ] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "D" => ℚ_[t] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "π" => onTensor (auxProjection t) a
set_option maxHeartbeats 2300000

open NegativeLines Shear
variable (c : AdelicBase F) (d : Fin 3 → Fˣ)
local notation "G" => groupOver (S) a d
local notation "L" => groupOver k a d
local notation "U" => GL (Fin 3) (T)
local notation "X" => (S)ˣ × GL (Fin 3) (T)
local notation "B" => matrixOver a d (S)
local notation "p" => pushGroup d (auxProjection t) a

local notation "R" => pelAway c d t a

def replacePEL (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] :
    ((groupOver (S) a d) × (groupOver k a d)) →* groupOver (S) a d where
  toFun z := ⟨((scalarFactors t).units (z.1.val.1,z.2.val.1),
    ((tensorFactors t a c).matrices (Fin 3)).units (z.1.val.2,z.2.val.2)),
    pel_equation_glue t c d _ z.1 z.2 ((scalarFactors t).units_proj _ _)
      (((tensorFactors t a c).matrices (Fin 3)).units_proj _ _)
      (fun u hu => (scalarFactors t).units_away _ _ ⟨u,hu⟩)
      (fun v hv => Units.ext (((tensorFactors t a c).matrices (Fin 3)).units_away _ _ ⟨v,hv⟩))⟩
  map_one' := Subtype.ext (Prod.ext (map_one (scalarFactors t).units) (map_one ((tensorFactors t a c).matrices (Fin 3)).units))
  map_mul' z w := Subtype.ext (Prod.ext (map_mul (scalarFactors t).units
    (z.1.val.1,z.2.val.1) (w.1.val.1,w.2.val.1)) (map_mul
      ((tensorFactors t a c).matrices (Fin 3)).units (z.1.val.2,z.2.val.2) (w.1.val.2,w.2.val.2)))

local notation "r" => replacePEL t c d a

theorem replacePEL_projection (g : G) (y : L) : p (r (g,y)) = y :=
  Subtype.ext (Prod.ext (Units.ext ((scalarFactors t).units_proj _ _))
    (Units.ext (((tensorFactors t a c).matrices (Fin 3)).units_proj _ _)))

theorem replacePEL_scalar (g : G) (y : L) (u : P) (hu : (t : 𝓞 ℚ) ∉ u.asIdeal) :
    (r (g,y)).val.1.val u = g.val.1.val u :=
  (scalarFactors t).units_away _ _ ⟨u,hu⟩

theorem replacePEL_matrix (g : G) (y : L) (w : Pl) (hw : (t : 𝓞 F) ∉ w.asIdeal) :
    pelMatrix c w a (r (g,y)).val.2 = pelMatrix c w a g.val.2 :=
  Units.ext (((tensorFactors t a c).matrices (Fin 3)).units_away _ _ ⟨w,hw⟩)

theorem pel_ext (g g' : G) (he : p g = p g')
    (ho : ∀ u : P, (t : 𝓞 ℚ) ∉ u.asIdeal → g.val.1.val u = g'.val.1.val u)
    (ho' : ∀ w : Pl, (t : 𝓞 F) ∉ w.asIdeal → pelMatrix c w a g.val.2 = pelMatrix c w a g'.val.2) :
    g = g' := by
  refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_))
  · exact (scalarFactors t).ext _ _ (congrArg (fun y : L => y.val.1.val) he)
      (fun u => ho u.val u.property)
  exact ((tensorFactors t a c).matrices (Fin 3)).ext _ _ (congrArg (fun y : L => y.val.2.val) he)
    (fun w => congrArg Units.val (ho' w.val w.property))

theorem replacePEL_continuous (st : Auxiliary.SplitAt E t) : Continuous (r) := by
  have h : Continuous (fun z : ↥(G) × ↥(L) => z.1.val) := continuous_subtype_val.comp continuous_fst
  have h' : Continuous (fun z : ↥(G) × ↥(L) => z.2.val) := continuous_subtype_val.comp continuous_snd
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  exact (((scalarFactors t).units_continuous (scalar_replace_continuous t)).comp
    (h.fst.prodMk h'.fst)).prodMk (((tensorFactors t a c).matrices_continuous
      (tensor_replace_continuous t a c st) (Fin 3)).comp (h.snd.prodMk h'.snd))

end
end ACSP.Picard.Sim.Away.Quadratic

