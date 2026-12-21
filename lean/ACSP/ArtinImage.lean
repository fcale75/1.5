import ACSP.InertiaReciprocity
import ACSP.NormLocalCharacter

/-! # Supported ideles lie in the image of the associated Galois character -/
namespace ACSP.FiniteIdeles
open Filter Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ

variable {p : HeightOneSpectrum (𝓞 F)} {A : Type} [CommGroup A] {P : FrobeniusPlaces F}

theorem Supported.outside {x : Ad} (s : Supported p x) (v : Pl) (ne : v ≠ p) :
    val v x = 1 := by
  apply WithZero.coe_injective
  rw [coe_val,s v ne,map_one,WithZero.coe_one]

theorem Uniformizer.value {x : Ad} (h : Uniformizer p x) :
    val p x = Multiplicative.ofAdd (-1 : ℤ) := by
  apply WithZero.coe_injective
  rw [coe_val,h.2]
  rfl

theorem supported_image {χ : Ad →* A} {η : Galois F →* A}
    (units : η '' (P.inertiaGroup p : Set (Galois F)) =
      χ '' {z | Supported p z ∧ z ∈ (integral F).units})
    (uniform : ∃ x, Uniformizer p x ∧ η (P.frob p) = χ x)
    {y : Ad} (sy : Supported p y) : χ y ∈ η.range := by
  obtain ⟨x,hx,eq⟩ := uniform
  let n := (val p y).toAdd
  have sup : Supported p (y*x^n) := by
    intro v ne
    change (component v (y*x^n)).val = 1
    have e : component v x = 1 := Units.ext (hx.1 v ne)
    rw [map_mul,map_zpow,e,one_zpow,mul_one,component_val,sy v ne]
  have unit : y*x^n ∈ (integral F).units := by
    apply (units_iff _).mpr
    intro v
    by_cases e : v = p
    · subst v
      rw [map_mul,map_zpow,hx.value,← ofAdd_zsmul]
      apply Multiplicative.toAdd.injective
      simp [n]
    exact sup.outside v e
  obtain ⟨g,_,hg⟩ := (show χ (y*x^n) ∈ η '' (P.inertiaGroup p : Set (Galois F)) by
    rw [units]; exact ⟨_,⟨sup,unit⟩,rfl⟩)
  exact ⟨g*(P.frob p ^ n)⁻¹,by rw [map_mul,hg,map_inv,map_zpow,eq,map_mul,map_zpow,mul_inv_cancel_right]⟩

theorem hit_prime {η : Galois F →* A} (lc : IsLocallyConstant η)
    (P : FrobeniusPlaces F) {S : Set Pl} (fin : S.Finite) {a : A} (ha : a ∈ η.range) :
    ∃ v ∉ S, η (P.frob v) = a := by
  obtain ⟨g,rfl⟩ := ha
  obtain ⟨t,⟨v,hv,conj⟩,hit⟩ := (P.dense fin.compl_mem_cofinite).exists_mem_open
    (lc.isOpen_fiber (η g)) ⟨g,rfl⟩
  obtain ⟨u,e⟩ := isConj_iff.mp (η.map_isConj conj)
  rw [mul_comm u, mul_inv_cancel_right] at e
  exact ⟨v,hv,e.symm.trans hit⟩

end
end ACSP.FiniteIdeles

