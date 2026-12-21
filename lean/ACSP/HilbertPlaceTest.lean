import ACSP.HilbertReciprocity

/-! # Detecting a nontrivial Hilbert symbol by totally positive rational parameters -/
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
open LocalGroups TwoLines

theorem positive_nonsquare (v : Pl) :
    ∃ d ∈ positiveElements F, ¬ IsSquare ((ιᵥ v) d.val) := by
  obtain ⟨π,hπ⟩ := exists_idele_uniformizer v
  obtain ⟨d,hd,h⟩ := positive_squares (Set.finite_singleton v) π
  refine ⟨d,hd,fun sq => ?_⟩
  have t := h v (Set.mem_singleton v)
  rw [map_div] at t
  have s : IsSquare (component v ((data F).δ d)) := (units_square_iff _).mpr sq
  have u := t.mul s
  rw [div_mul_cancel] at u
  obtain ⟨x,hx⟩ := u
  let y := atOnePlace v x
  have eq : val v π = val v (y*y) := by
    apply WithZero.coe_injective
    rw [coe_val,coe_val,← component_val,← component_val,map_mul,hx,
      show component v y = x from atOnePlace_same _ _]
  rw [hπ.value,map_mul] at eq
  have e : (-1 : ℤ) = (val v y).toAdd + (val v y).toAdd := congrArg Multiplicative.toAdd eq
  omega

theorem hilbertAt_nontrivial (v : Pl) :
    ∃ d ∈ positiveElements F, ∃ a ∈ positiveElements F, hilbertAt v d a ≠ 1 := by
  obtain ⟨d,hd,sq⟩ := positive_nonsquare v
  have ns : ¬ IsSquare d.val := fun h => sq (h.map _)
  obtain ⟨χ,_,ne,ker⟩ := norm_character ns
  obtain ⟨x,hx⟩ := norm_detects ns ker ne sq
  obtain ⟨a,ha,h⟩ := positive_squares (Set.finite_singleton v) (atOnePlace v x)
  refine ⟨d,hd,a,ha,fun e => hx ((local_norm_kernel ns ker ne v x).mpr ?_)⟩
  have m : component v ((data F).δ a) ∈ binaryGroup ((ιᵥ v) d.val) :=
    (normSymbol_one _ _).mp e
  have t := h v (Set.mem_singleton v)
  rw [map_div,atOnePlace_same] at t
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp ((units_square_iff _).mp t)
  have u : x / component v ((data F).δ a) ∈ binaryGroup ((ιᵥ v) d.val) :=
    (binary_mem _ _).mpr ⟨r,0,by simp [hr]⟩
  have z := (binaryGroup _).mul_mem u m
  rwa [div_mul_cancel] at z

end
end ACSP.QuadraticForms
