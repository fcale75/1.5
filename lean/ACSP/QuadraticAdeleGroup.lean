import ACSP.QuadraticAdeleEntries

/-! # The full group away from the auxiliary prime in quadratic coordinates -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section

open Local
variable {F : Type} [Field F] [NumberField F] {a : F}
local notation "E" => QuadraticAlgebra F a 0
local notation "A" => 𝔸ᶠ[F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "α" => algebraMap F 𝔸ᶠ[F] a
local notation "D" => QuadraticAlgebra 𝔸ᶠ[F] (algebraMap F 𝔸ᶠ[F] a) 0
variable (v : HeightOneSpectrum (𝓞 F))
local notation "L" => v.adicCompletion F
local notation "i" => algebraMap F (v.adicCompletion F)
local notation "Q" => QuadraticAlgebra (v.adicCompletion F) (algebraMap F (v.adicCompletion F) a) 0
variable [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local instance : NumberField E := NumberField.of_module_finite F E
variable (t : ℕ) (H : Mat (QuadraticAlgebra F a 0))

def AwayConditions (x : Raw a) : Prop :=
  (∀ u : P, (t : 𝓞 ℚ) ∈ u.asIdeal → x.1.val u = 1) ∧
  (∀ v : Pl, (t : 𝓞 F) ∈ v.asIdeal → evalMatrix v a x = 1) ∧
  ∀ v : Pl, (t : 𝓞 F) ∉ v.asIdeal →
    similitude (algebraMap F (v.adicCompletion F) a)
      ((extend a (algebraMap F (v.adicCompletion F))).mapMatrix H)
      (evalMultiplier v x.1) (evalMatrix v a x)

omit [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)] in
theorem equations_iff (x : Raw a) :
    toBlocks a x ∈ equations v H ↔
      similitude (i a) ((extend a (i)).mapMatrix H) (evalMultiplier v x.1) (evalMatrix v a x) := by
  let X := (matAt v (toBlocks a x)).val
  let G := (Pairing.embed i a).mapMatrix Hᵀ
  change (Commute X ((Pairing.embed i a).mapMatrix (Matrix.scalar (Fin 3) QuadraticAlgebra.omega)) ∧
    Pairing.dual X * G * X = evalMultiplier v x.1 • G) ↔ _
  unfold X G
  rw [at_blocks,embeds_delta,form_at,block_similitude]
  exact and_iff_right ((centralizer_units _ _).mpr ⟨_,rfl⟩)

theorem away_iff (x : Raw a) :
    toBlocks a x ∈ (full t H).T ↔ AwayConditions t H x := by
  constructor
  · rintro ⟨⟨hm,hg⟩,he⟩
    refine ⟨fun u hu => ?_,fun w hw => ?_,fun w hw =>
      (equations_iff w H x).mp (Subgroup.mem_iInf.mp he ⟨w,hw⟩)⟩
    · have h : scalarAt F u (toBlocks a x) = 1 := Subgroup.mem_iInf.mp hm ⟨u,hu⟩
      exact congrArg Units.val h
    have h : matAt w (toBlocks a x) = 1 := Subgroup.mem_iInf.mp hg ⟨w,hw⟩
    rw [at_blocks] at h
    exact onGL_injective _ (h.trans (map_one _).symm)
  rintro ⟨hm,hg,he⟩
  refine ⟨⟨Subgroup.mem_iInf.mpr fun u => ?_,Subgroup.mem_iInf.mpr fun w => ?_⟩,
    Subgroup.mem_iInf.mpr fun w => (equations_iff w.val H x).mpr (he w.val w.property)⟩
  · exact Units.ext (hm u.val u.property)
  change matAt w.val (toBlocks a x) = 1
  rw [at_blocks,hg w.val w.property,map_one]

theorem full_commutes (x : (full t H).T) :
    Commute x.val.2.val (deltaMatrix α) := by
  apply matAt_ext
  intro w
  rw [map_mul,map_mul,delta_at]
  change Commute (matAt w x.val).val
    ((Pairing.embed (algebraMap F (w.adicCompletion F)) a).mapMatrix
      (Matrix.scalar (Fin 3) QuadraticAlgebra.omega))
  by_cases h : (t : 𝓞 F) ∈ w.asIdeal
  · have eq : matAt w x.val = 1 := Subgroup.mem_iInf.mp x.property.1.2 ⟨w,h⟩
    rw [eq,Units.val_one]
    exact Commute.one_left _
  have hw : x.val ∈ equations w H := Subgroup.mem_iInf.mp x.property.2 ⟨w,h⟩
  exact hw.1

def awayGroup : Subgroup (Raw a) := (full t H).T.comap (toBlocks a)

theorem mem_awayGroup (x : Raw a) : x ∈ awayGroup t H ↔ AwayConditions t H x :=
  away_iff t H x

def asBlocks : awayGroup t H →* (full t H).T :=
  (toBlocks a).subgroupComap (full t H).T

theorem asBlocks_bijective : Function.Bijective (asBlocks t H) := by
  refine ⟨fun _ _ h => Subtype.ext (toBlocks_injective (congrArg Subtype.val h)),?_⟩
  intro x
  obtain ⟨Y,hY⟩ := (centralizer_units α x.val.2).mp (full_commutes t H x)
  have e : toBlocks a (x.val.1,Y) = x.val := Prod.ext rfl hY
  have h : (x.val.1,Y) ∈ awayGroup t H := show toBlocks a _ ∈ (full t H).T by
    rw [e]
    exact x.property
  exact ⟨⟨_,h⟩,Subtype.ext e⟩

end
end ACSP.Picard.Sim.Away.Quadratic
