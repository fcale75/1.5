import ACSP.AdelicSimilitudeEquation

/-! # The adelic PEL subgroup with identity component at the auxiliary prime -/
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

set_option maxHeartbeats 720000

def pelMatrix (c : AdelicBase F) (v : HeightOneSpectrum (𝓞 F))
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] :
    GL (Fin 3) ((S) ⊗[ℚ] (QuadraticAlgebra F a 0)) →* GL (Fin 3) (Coeff v a) :=
  GeneralLinearGroup.map («R» := 𝔸ᶠ[ℚ] ⊗[ℚ] (QuadraticAlgebra F a 0))
    («S» := Coeff v a) (n := Fin 3) (localTensorEntry a c v)

def pelAway (c : AdelicBase F) (d : Fin 3 → Fˣ) (t : ℕ) (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] :
    Subgroup ((S)ˣ × GL (Fin 3) ((S) ⊗[ℚ] (QuadraticAlgebra F a 0))) where
  carrier := {x | x ∈ groupOver (S) a d ∧
    (∀ u : P, (t : 𝓞 ℚ) ∈ u.asIdeal → x.1.val u = 1) ∧
    ∀ w : Pl, (t : 𝓞 F) ∈ w.asIdeal →
      pelMatrix c w a x.2 = 1}
  one_mem' := ⟨Subgroup.one_mem _,fun _ _ => rfl,fun w _ => map_one (pelMatrix c w a)⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨Subgroup.mul_mem _ hx.1 hy.1,fun u hu => ?_,fun w hw => ?_⟩
    · change x.1.val u * y.1.val u = 1
      rw [hx.2.1 u hu,hy.2.1 u hu,one_mul]
    rw [Prod.snd_mul,map_mul,hx.2.2 w hw,hy.2.2 w hw,one_mul]
  inv_mem' := by
    intro x hx
    refine ⟨Subgroup.inv_mem _ hx.1,fun u hu => ?_,fun w hw => ?_⟩
    · have e := congrArg (fun z : S => z u) x.1.val_inv
      change x.1.val u * (x.1⁻¹).val u = 1 at e
      rw [hx.2.1 u hu,one_mul] at e
      exact e
    rw [Prod.snd_inv,map_inv,hx.2.2 w hw,inv_one]

theorem pelAway_iff (x : (S)ˣ × (U)) :
    x ∈ pelAway c d t a ↔ adelicPairs a c x ∈ awayGroup t (H) := by
  rw [mem_awayGroup]
  change (x ∈ groupOver (S) a d ∧ _) ↔ _
  rw [adelic_equation a c d]
  constructor
  · rintro ⟨he,hm,hg⟩
    exact ⟨hm,hg,fun w _ => he w⟩
  rintro ⟨hm,hg,he⟩
  refine ⟨fun w => ?_,hm,hg⟩
  by_cases hw : (t : 𝓞 F) ∈ w.asIdeal
  · have hu : (t : 𝓞 ℚ) ∈ (w.under (𝓞 ℚ)).asIdeal := by
      change algebraMap (𝓞 ℚ) (𝓞 F) (t : 𝓞 ℚ) ∈ w.asIdeal
      rwa [map_natCast]
    have m : evalMultiplier w x.1 = 1 := by
      change liftScalar w ((adelicPairs a c x).1.val (w.under (𝓞 ℚ))) = _
      rw [hm _ hu,map_one]
    rw [m,hg w hw]
    simp [similitude]
  exact he w hw

def pelAwayEquiv (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] :
    pelAway c d t a ≃* awayGroup t (diagonalForm a d) where
  toFun x := ⟨adelicPairs a c x.val,(pelAway_iff c d t _).mp x.property⟩
  invFun x := ⟨(adelicPairs a c).symm x.val,(pelAway_iff c d t _).mpr (by
    rw [MulEquiv.apply_symm_apply]; exact x.property)⟩
  left_inv x := Subtype.ext ((adelicPairs a c).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((adelicPairs a c).apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (map_mul (adelicPairs a c) x.val y.val)

theorem pelAway_scalar (x : pelAway c d t a) :
    (pelAwayEquiv c d t a x).val.1 = x.val.1 := rfl

theorem pelAway_matrix (x : pelAway c d t a) :
    evalMatrix v a (pelAwayEquiv c d t a x).val =
      pelMatrix c v a x.val.2 := rfl

end
end ACSP.Picard.Sim.Away.Quadratic
