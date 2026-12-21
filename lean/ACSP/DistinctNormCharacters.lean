import ACSP.BoundedDiscrepancy

/-! # A quadratic character trivial on norms determines the quadratic extension -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Hecke QuadraticForms FiniteIdeles SquareClasses
open scoped Classical nonZeroDivisors NumberField.AdeleRing
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)
local notation "Ad" => 𝔸ᶠ[K]ˣ
local notation "A₀" => (Ideal (𝓞 K))⁰
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion K v
local notation "ιᵥ" v:max => algebraMap K (HeightOneSpectrum.adicCompletion K v)
variable {S : Set (HeightOneSpectrum (𝓞 K))} {q : HeightOneSpectrum (𝓞 K)}

variable {a b : K} {χ : 𝔸ᶠ[K]ˣ →* C2}
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero

theorem norm_character_unique (na : ¬ IsSquare a) (nb : ¬ IsSquare b)
    (ne : χ ≠ 1) (ka : globalNormSubgroup a ≤ χ.ker)
    (kb : globalNormSubgroup b ≤ χ.ker) : IsSquare (a*b) := by
  by_contra ns
  have ha : a ≠ 0 := fun e => na (e.symm ▸ IsSquare.zero)
  have hb : b ≠ 0 := fun e => nb (e.symm ▸ IsSquare.zero)
  obtain ⟨ψ,_,nt,k⟩ := norm_character ns
  choose π hπ using fun v : Pl => exists_idele_uniformizer v
  have bad := BoundedPrimeSum.of_finite (eventually_cofinite.mp
    ((good_norm_places ha).and (unit_outside hb)))
  have small := (bad.union (norm_discrepancy hπ na ne ka)).union
    (norm_discrepancy hπ nb ne kb)
  apply norm_negative hπ ns nt k
  apply small.mono
  intro v hv
  by_contra out
  have hv' : ¬ IsSquare ((ιᵥ v) (a*b)) := fun sq =>
    hv (k (split_supported (mul_ne_zero ha hb) sq (hπ v).1))
  have g : (‖(2 : Kᵥ v)‖ = 1 ∧ ‖(ιᵥ v) a‖ = 1) ∧ ‖(ιᵥ v) b‖ = 1 :=
    not_not.mp fun bad' => out (Or.inl (Or.inl bad'))
  rw [map_mul] at hv'
  by_cases h : χ (π v) = 1
  · have sa : IsSquare ((ιᵥ v) a) := not_not.mp fun n => out (Or.inl (Or.inr ⟨h,n⟩))
    have sb : IsSquare ((ιᵥ v) b) := not_not.mp fun n => out (Or.inr ⟨h,n⟩)
    exact hv' (sa.mul sb)
  exact hv' (nonsquare_units_mul v g.1.1 g.1.2 g.2
    (fun s => h (ka (split_supported ha s (hπ v).1)))
    (fun s => h (kb (split_supported hb s (hπ v).1))))

theorem norm_subgroup_distinguishes (na : ¬ IsSquare a) (nb : ¬ IsSquare b)
    (h : globalNormSubgroup a ≤ globalNormSubgroup b) : IsSquare (a*b) := by
  obtain ⟨χ,_,ne,ker⟩ := norm_character nb
  exact norm_character_unique na nb ne (h.trans ker) ker

end
end ACSP.PrimeSeries
