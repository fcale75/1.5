import ACSP.RayUniqueness

/-! # The quadratic norm quotient has order two -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F] {d : F}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "E" => QuadraticAlgebra F d 0
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))} {q : HeightOneSpectrum (𝓞 F)}


theorem globalNormSubgroup.kernel (ns : ¬ IsSquare d) {χ : Ad →* C2}
    (ne : χ ≠ 1) (ker : globalNormSubgroup d ≤ χ.ker) :
    globalNormSubgroup d = χ.ker := by
  obtain ⟨S,_,pr,_,eq⟩ := globalNormSubgroup.finite_level ns
  have sq (y : Ad) : y^2 ∈ globalNormSubgroup d := eq.symm ▸ normRay.squares d pr y
  refine le_antisymm ker fun x hx => ?_
  by_contra bad
  obtain ⟨ψ,_,kp,hp⟩ := quadratic_separation _ (globalNormSubgroup.open_group ns) sq bad
  have h : ψ ≠ 1 := by
    rintro rfl
    exact (by decide : (1 : C2) ≠ Multiplicative.ofAdd 1) hp
  have e := DFunLike.congr_fun (PrimeSeries.norm_dependent ns ne h ker kp) x
  rw [MonoidHom.mul_apply,MonoidHom.mem_ker.mp hx,one_mul,hp,MonoidHom.one_apply] at e
  exact (by decide : (1 : C2) ≠ Multiplicative.ofAdd 1) e.symm

theorem globalNormSubgroup.equiv (ns : ¬ IsSquare d) :
    Nonempty ((Ad ⧸ globalNormSubgroup d) ≃* C2) := by
  obtain ⟨χ,_,ne,ker⟩ := norm_character ns
  obtain ⟨x,hx⟩ : ∃ x, χ x ≠ 1 := by
    by_contra! h
    exact ne (MonoidHom.ext h)
  have onto : Function.Surjective χ := by
    intro y
    have cases : ∀ a b : C2, a ≠ 1 → b = 1 ∨ b = a := by decide
    rcases cases _ y hx with rfl|rfl
    · exact ⟨1,map_one χ⟩
    exact ⟨x,rfl⟩
  rw [globalNormSubgroup.kernel ns ne ker]
  exact ⟨QuotientGroup.quotientKerEquivOfSurjective χ onto⟩

theorem globalNormSubgroup.order_two (ns : ¬ IsSquare d) :
    Nat.card (Ad ⧸ globalNormSubgroup d) = 2 := by
  obtain ⟨e⟩ := globalNormSubgroup.equiv ns
  rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card]
  decide

end
end ACSP.QuadraticForms
