import ACSP.AdelicAwayGroup

/-! # Rational points away from the auxiliary prime

The point in the tower is characterized by agreement away from t with the
adelic image under the PEL functor. -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Geometric
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section
variable {F : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
open Local NegativeLines
local notation "S" => 𝔸ᶠ[ℚ]
local notation "A" => 𝔸ᶠ[F]
local notation "T" => 𝔸ᶠ[ℚ] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "D" => QuadraticAlgebra 𝔸ᶠ[F] (algebraMap F 𝔸ᶠ[F] a) 0
local notation "U" => GL (Fin 3) (T)
variable (c : AdelicBase F) (d : Fin 3 → Fˣ)
variable (v : HeightOneSpectrum (𝓞 F))
local notation "i" => algebraMap F (v.adicCompletion F)
variable (t : ℕ)
local notation "H" => diagonalForm a d

set_option maxHeartbeats 1200000

theorem pelAway_ext {x y : pelAway c d t a}
    (hm : ∀ u : P, (t : 𝓞 ℚ) ∉ u.asIdeal → x.val.1.val u = y.val.1.val u)
    (hg : ∀ w : Pl, (t : 𝓞 F) ∉ w.asIdeal →
      pelMatrix c w a x.val.2 = pelMatrix c w a y.val.2) : x = y := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    apply FiniteAdeleRing.ext
    intro u
    by_cases hu : (t : 𝓞 ℚ) ∈ u.asIdeal
    · exact (x.property.2.1 u hu).trans (y.property.2.1 u hu).symm
    exact hm u hu
  apply Units.ext
  apply (local_matrix_eq a c _ _).mpr
  intro w
  by_cases hw : (t : 𝓞 F) ∈ w.asIdeal
  · exact congrArg Units.val ((x.property.2.2 w hw).trans (y.property.2.2 w hw).symm)
  exact congrArg Units.val (hg w hw)

def pelAdelicPoint (g : GU (H)) :=
  pushGroup d (Algebra.ofId ℚ (S)) a (rationalGroup a d g)

theorem pelAdelic_scalar (g : GU (H)) (u : P) :
    (pelAdelicPoint d g).val.1.val u = algebraMap ℚ (u.adicCompletion ℚ) g.val.1.val := rfl

theorem pelAdelic_matrix (g : GU (H)) :
    (pelMatrix c v a (pelAdelicPoint d g).val.2).val =
    (extend a (i)).mapMatrix g.val.2.val := by
  apply Matrix.ext
  intro j k
  change localTensorEntry a c v (((Algebra.ofId ℚ (S)) 1) ⊗ₜ[ℚ] g.val.2.val j k) = _
  rw [map_one,local_right]
  rfl

def pelDiagonal (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] :
    GU (diagonalForm a d) →* pelAway c d t a :=
  (pelAwayEquiv c d t a).symm.toMonoidHom.comp (diagonalAway t (diagonalForm a d))

theorem pelDiagonal_agrees (g : GU (H)) :
    pelAwayEquiv c d t a (pelDiagonal c d t a g) = diagonalAway t (H) g :=
  (pelAwayEquiv c d t a).apply_symm_apply _

theorem pelDiagonal_iff (g : GU (H)) (x : pelAway c d t a) :
    x = pelDiagonal c d t a g ↔
    (∀ u : P, (t : 𝓞 ℚ) ∉ u.asIdeal → x.val.1.val u = (pelAdelicPoint d g).val.1.val u) ∧
    ∀ w : Pl, (t : 𝓞 F) ∉ w.asIdeal →
      pelMatrix c w a x.val.2 = pelMatrix c w a (pelAdelicPoint d g).val.2 := by
  have hm (u : P) (hu : (t : 𝓞 ℚ) ∉ u.asIdeal) :
      (pelDiagonal c d t a g).val.1.val u = (pelAdelicPoint d g).val.1.val u := by
    rw [← pelAway_scalar c d t,pelDiagonal_agrees,diagonal_multiplier _ _ _ u hu,
      pelAdelic_scalar]
  have hg (w : Pl) (hw : (t : 𝓞 F) ∉ w.asIdeal) :
      pelMatrix c w a (pelDiagonal c d t a g).val.2 =
        pelMatrix c w a (pelAdelicPoint d g).val.2 := by
    apply Units.ext
    rw [← pelAway_matrix c d w t,pelDiagonal_agrees,diagonal_matrix w t _ g hw,
      pelAdelic_matrix]
  constructor
  · rintro rfl
    exact ⟨hm,hg⟩
  rintro ⟨h,k⟩
  exact pelAway_ext c d t (fun u hu => (h u hu).trans (hm u hu).symm)
    (fun w hw => (k w hw).trans (hg w hw).symm)

end
end ACSP.Picard.Sim.Away.Quadratic
