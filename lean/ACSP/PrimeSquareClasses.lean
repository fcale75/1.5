import ACSP.RayPrescription
import ACSP.RayClasses

/-! # A totally positive prime element away from S with prescribed square classes in S -/
namespace ACSP.FiniteIdeles
open Filter Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ

/-- Allow poles in S. At a single new place the valuation is one,
and at all other places outside S it is zero. The local square
classes at S are arbitrary. -/
def PrimeApproximation (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : ∀ v : HeightOneSpectrum (𝓞 F), (v.adicCompletion F)ˣ),
    ∃ (q : HeightOneSpectrum (𝓞 F)) (_ : q ∉ S) (a : Fˣ), (∀ σ : F →+* ℝ, 0 < σ a.val) ∧
      (∀ v ∈ S, IsSquare (localization v a * (x v)⁻¹)) ∧
      val q ((data F).δ a) = Multiplicative.ofAdd (-1 : ℤ) ∧
      ∀ v ∉ S, v ≠ q → val v ((data F).δ a) = 1

theorem prime_approximation {P : FrobeniusPlaces F} (cft : ClassFieldTheory P) :
    PrimeApproximation F := by
  intro S x
  let χ := QuotientGroup.mk' (squareRay (S : Set Pl))
  obtain ⟨fin,lc⟩ := squareRay.quotient S.finite_toSet
  obtain ⟨η,hη,units,uniform⟩ := cft (A := Ad ⧸ squareRay (S : Set Pl)) χ fin lc
    (fun a ha => squareRay.positive (S := (S : Set Pl)) a ha)
  have im := η.range.inv_mem (prescribe_image S x units uniform)
  obtain ⟨q,hq,hit⟩ := hit_prime hη P S.finite_toSet im
  obtain ⟨π,hπ,eq⟩ := uniform q
  have mem : π * prescribe S x ∈ squareRay (S : Set Pl) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change χ _ = 1
    rw [map_mul,← eq,hit]
    exact inv_mul_cancel _
  obtain ⟨_,⟨a,ha,rfl⟩,u,hu,e⟩ := Subgroup.mem_sup.mp mem
  have ea : (data F).δ a = π * prescribe S x * u⁻¹ := by rw [← e,mul_inv_cancel_right]
  have hv (v : Pl) (out : v ∉ S) : val v ((data F).δ a) = val v π := by
    rw [ea,map_mul,map_mul,map_inv,prescribe_outside S x v out,(units_iff _).mp hu.1 v,
      inv_one,mul_one,mul_one]
  refine ⟨q,hq,a,ha,?_,(hv q hq).trans hπ.value,
    fun v out ne => (hv v out).trans (hπ.1.outside v ne)⟩
  intro v ins
  have away : component v π = 1 := Units.ext (hπ.1 v (by rintro rfl; contradiction))
  change IsSquare (component v ((data F).δ a) * (x v)⁻¹)
  rw [ea,map_mul,map_mul,map_inv,away,one_mul,prescribe_inside S x v ins,mul_comm (x v),
    mul_inv_cancel_right]
  exact (hu.2 v ins).inv

end
end ACSP.FiniteIdeles

