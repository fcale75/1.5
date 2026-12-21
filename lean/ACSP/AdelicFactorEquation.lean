import ACSP.AdelicFactorMaps

/-! # The adelic similitude equation at and away from the auxiliary prime -/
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
set_option maxHeartbeats 1500000

open NegativeLines Shear
variable (c : AdelicBase F) (d : Fin 3 → Fˣ)
local notation "G" => groupOver (S) a d
local notation "L" => groupOver k a d
local notation "U" => GL (Fin 3) (T)
local notation "X" => (S)ˣ × GL (Fin 3) (T)
local notation "B" => matrixOver a d (S)
local notation "p" => pushGroup d (auxProjection t) a

theorem pel_equation_local (x : X) (w : Pl) :
    (localTensorEntry a c w).mapMatrix (x.2.valᵀ * (B) * ((starOver a (S)).toRingHom.mapMatrix x.2.val)) =
      (localTensorEntry a c w).mapMatrix ((x.1.val ⊗ₜ[ℚ] (1:E)) • (B)) ↔
    similitude (algebraMap F (w.adicCompletion F) a)
      ((extend a (algebraMap F (w.adicCompletion F))).mapMatrix (diagonalForm a d))
      (evalMultiplier w x.1) (evalMatrix w a (adelicPairs a c x)) := by
  let j := localTensorEntry a c w
  let Y := (evalMatrix w a (adelicPairs a c x)).val
  have hH : j.mapMatrix (matrixOver a d (S)) =
      (extend a (algebraMap F (w.adicCompletion F))).mapMatrix (diagonalForm a d) :=
    Matrix.ext fun i₁ l => local_right a c w (diagonalForm a d i₁ l)
  have hs : j.mapMatrix ((starOver a (S)).toRingHom.mapMatrix x.2.val) =
      (starRingEnd (Coeff w a)).mapMatrix Y :=
    Matrix.ext fun i₁ l => local_star a c w (x.2.val i₁ l)
  have hm : j.mapMatrix ((x.1.val ⊗ₜ[ℚ] (1:E)) • matrixOver a d (S)) =
      algebraMap _ (Coeff w a) (evalMultiplier w x.1) • j.mapMatrix (matrixOver a d (S)) := by
    apply Matrix.ext
    intro i₁ l
    change localTensorEntry a c w ((x.1.val ⊗ₜ[ℚ] (1:E)) * _) = _ * _
    rw [map_mul,local_left]
    rfl
  rw [map_mul,map_mul,hs,hm,hH]
  rfl


theorem pel_equation_projection (x : X) :
    (π).mapMatrix (x.2.valᵀ * (B) * ((starOver a (S)).toRingHom.mapMatrix x.2.val)) =
      (π).mapMatrix ((x.1.val ⊗ₜ[ℚ] (1:E)) • (B)) ↔
      (Units.map (auxProjection t).toRingHom.toMonoidHom x.1,
        mapTensor (auxProjection t) a x.2) ∈ (L) := by
  let u := π
  have hs : u.mapMatrix ((starOver a (S)).toRingHom.mapMatrix x.2.val) =
      (starOver a k).toRingHom.mapMatrix (u.mapMatrix x.2.val) :=
    Matrix.ext fun _ _ => onTensor_star (auxProjection t) _
  have ht : u.mapMatrix x.2.valᵀ = (u.mapMatrix x.2.val)ᵀ := rfl
  have sm : u.mapMatrix ((x.1.val ⊗ₜ[ℚ] (1:E)) • (B)) =
      (auxProjection t x.1.val ⊗ₜ[ℚ] (1:E)) • u.mapMatrix (B) :=
    Matrix.ext fun i j => map_mul u (x.1.val ⊗ₜ[ℚ] (1:E)) ((B) i j)
  rw [map_mul,map_mul,hs,ht,sm,show u.mapMatrix (B) = _ from onTensor_matrix d (auxProjection t) a]
  rfl

theorem pel_equation_glue (x : X) (g : G) (y : L)
    (hm : auxProjection t x.1.val = y.val.1.val) (hX : (π).mapMatrix x.2.val = y.val.2.val)
    (ho : ∀ u : P, (t : 𝓞 ℚ) ∉ u.asIdeal → x.1.val u = g.val.1.val u)
    (ho' : ∀ w : Pl, (t : 𝓞 F) ∉ w.asIdeal → pelMatrix c w a x.2 = pelMatrix c w a g.val.2) :
    x ∈ (G) := by
  change algebraEquation (S) d x.1 x.2
  unfold algebraEquation
  apply ((tensorFactors t a c).matrices (Fin 3)).ext
  · apply (pel_equation_projection t d x).mpr
    rw [show (Units.map (auxProjection t).toRingHom.toMonoidHom x.1,
      mapTensor (auxProjection t) a x.2) = y.val from Prod.ext (Units.ext hm) (Units.ext hX)]
    exact y.property
  rintro ⟨w,hw⟩
  apply (pel_equation_local c d x w).mpr
  have hs : evalMultiplier w x.1 = evalMultiplier w g.val.1 :=
    congrArg (liftScalar w) (ho _ (under_away w hw))
  have hg : evalMatrix w a (adelicPairs a c x) =
      evalMatrix w a (adelicPairs a c g.val) := ho' w hw
  rw [hs,hg]
  exact (adelic_equation a c d g.val).mp g.property w

end
end ACSP.Picard.Sim.Away.Quadratic

