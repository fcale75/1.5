import ACSP.QuadraticDualBound

/-! # The narrow quotient with squares at S and units away from S -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιᵥ" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))}

def narrowSquares (S : Set Pl) : Subgroup Ad :=
  (positiveElements F).map (data F).δ ⊔ normLevel 0 S

abbrev NarrowClasses (S : Set Pl) := Ad ⧸ narrowSquares S

theorem zero_binary (L : Type) [Field L] (x : Lˣ) :
    x ∈ binaryGroup 0 ↔ IsSquare x.val := by
  rw [binary_mem,isSquare_iff_exists_sq]
  simp [eq_comm]

theorem narrowSquares.finite (fin : S.Finite) : Finite (NarrowClasses S) := by
  have h := (squareRay.quotient fin).1
  rw [Set.range_eq_univ.mpr (QuotientGroup.mk'_surjective _)] at h
  have := Set.finite_univ_iff.mp h
  have le : squareRay S ≤ narrowSquares S := by
    apply sup_le_sup_left
    intro x hx
    refine ⟨fun v hv => ?_,fun v _ => (units_iff _).mp hx.1 v⟩
    rw [map_zero,zero_binary]
    exact (hx.2 v hv).map (Units.coeHom _)
  exact Finite.of_surjective _ (QuotientGroup.map_surjective_of_surjective
    (squareRay S) (narrowSquares S) (MonoidHom.id Ad) (QuotientGroup.mk'_surjective _) le)

theorem narrowSquares.le_ray (d : F) : narrowSquares S ≤ normRay d S := by
  refine sup_le_sup (Subgroup.map_mono (fun _ hx σ _ => hx σ)) ?_
  intro x hx
  refine ⟨fun v hv => ?_,hx.2⟩
  have h := hx.1 v hv
  rw [map_zero,zero_binary,isSquare_iff_exists_sq] at h
  obtain ⟨y,e⟩ := h
  exact (binary_mem _ _).mpr ⟨y,0,by simp [e]⟩

def ContainsTwo (S : Set Pl) : Prop :=
  ∀ v ∉ S, (2 : 𝓞 F) ∉ v.asIdeal

attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero

theorem sUnit_good (two : ContainsTwo S) (x : sUnits S) : GoodNormPlaces x.val.val S := by
  intro v hv
  have norm (a : Fˣ) (e : val v ((data F).δ a) = 1) : ‖(ιᵥ v) a.val‖ = 1 := by
    rw [Valued.toNormedField.norm_eq_one_iff]
    have h := coe_val v ((data F).δ a)
    rw [e,WithZero.coe_one] at h
    exact h.symm
  have h := norm (Units.mk0 (2:F) two_ne_zero) ((awayFromTwo_iff v).mpr (two v hv))
  change ‖(ιᵥ v) (2:F)‖ = 1 at h
  rw [map_ofNat] at h
  exact ⟨h,norm x.val ((agrees v x.val).trans (x.property v hv))⟩

theorem narrowSquares.le_norm (two : ContainsTwo S) (x : sUnits S) :
    narrowSquares S ≤ globalNormSubgroup x.val.val :=
  (narrowSquares.le_ray _).trans (normRay.le_global (sUnit_good two x))

end
end ACSP.QuadraticForms
