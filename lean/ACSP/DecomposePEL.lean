import ACSP.ReplacePEL

/-! # The finite adelic group as a product of two PEL factors -/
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

local notation "r" => replacePEL t c d a

theorem replacePEL_away (g : G) :
    (r (g,1)).val ∈ (R) := by
  refine ⟨(r (g,1)).property,?_,?_⟩
  · intro u hu
    have eq := scalarFactors_prime t g.val.1 1 u hu
    have eq' := scalarFactors_prime t 1 1 u hu
    rw [show (1,1) = (1 : (S)ˣ × kˣ) from rfl,map_one] at eq'
    exact eq.trans eq'.symm
  intro v hv
  rw [← map_one (pelMatrix c v a)]
  apply Units.ext
  apply Matrix.ext
  intro i j
  have eq := tensorFactors_prime t a c g.val.2 1 v hv i j
  have eq' := tensorFactors_prime t a c 1 1 v hv i j
  rw [show (1,1) = (1 : GL (Fin 3) (T) × GL (Fin 3) (D)) from rfl,map_one] at eq'
  exact eq.trans eq'.symm

def omitPEL (a : F) [Fact (∀ z : F, z^2 ≠ a + 0*z)] :
    groupOver (S) a d →* pelAway c d t a where
  toFun g := ⟨(replacePEL t c d a (g,1)).val,replacePEL_away t c d g⟩
  map_one' := Subtype.ext (congrArg (fun x : groupOver (S) a d => x.val) (map_one (replacePEL t c d a)))
  map_mul' g h := Subtype.ext (congrArg (fun x : groupOver (S) a d => x.val) ((congrArg
    (replacePEL t c d a) (show (g*h,(1 : groupOver k a d)) = (g,1) * (h,1) by simp)).trans
    (map_mul (replacePEL t c d a) (g,1) (h,1))))

local notation "o" => omitPEL t c d a

theorem omitPEL_agrees (g : G) (x : R) :
    o g = x ↔
    (∀ u : P, (t : 𝓞 ℚ) ∉ u.asIdeal → x.val.1.val u = g.val.1.val u) ∧
    ∀ w : Pl, (t : 𝓞 F) ∉ w.asIdeal → pelMatrix c w a x.val.2 = pelMatrix c w a g.val.2 := by
  constructor
  · rintro rfl
    exact ⟨replacePEL_scalar t c d g 1,replacePEL_matrix t c d g 1⟩
  rintro ⟨h,h'⟩
  exact pelAway_ext c d t
    (fun u hu => (replacePEL_scalar t c d g 1 u hu).trans (h u hu).symm)
    (fun w hw => (replacePEL_matrix t c d g 1 w hw).trans (h' w hw).symm)

def decomposePEL (a : F) [Fact (∀ z : F, z^2 ≠ a + 0*z)] :
    groupOver (S) a d ≃* (pelAway c d t a × groupOver k a d) where
  toFun g := (omitPEL t c d a g,pushGroup d (auxProjection t) a g)
  invFun z := replacePEL t c d a (⟨z.1.val,z.1.property.1⟩,z.2)
  map_mul' g h := Prod.ext (map_mul (omitPEL t c d a) g h) (map_mul (pushGroup d (auxProjection t) a) g h)
  left_inv g := by
    let x : groupOver (S) a d := ⟨(omitPEL t c d a g).val,(omitPEL t c d a g).property.1⟩
    apply pel_ext t c d
    · exact replacePEL_projection t c d x _
    · exact fun u hu => (replacePEL_scalar t c d x _ u hu).trans (replacePEL_scalar t c d g 1 u hu)
    exact fun w hw => (replacePEL_matrix t c d x _ w hw).trans (replacePEL_matrix t c d g 1 w hw)
  right_inv z := by
    let x : groupOver (S) a d := ⟨z.1.val,z.1.property.1⟩
    refine Prod.ext ((omitPEL_agrees t c d _ _).mpr ⟨?_,?_⟩) (replacePEL_projection t c d x z.2)
    · exact fun u hu => (replacePEL_scalar t c d x z.2 u hu).symm
    exact fun w hw => (replacePEL_matrix t c d x z.2 w hw).symm

end
end ACSP.Picard.Sim.Away.Quadratic

