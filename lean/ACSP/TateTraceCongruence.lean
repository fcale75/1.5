import ACSP.OneTateLattice

/-! # Using a congruent lift at the place above two -/
namespace ACSP.Hecke.Wild
open OddDivision
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {π : order (PadicAlgCl 2) →+* k}
local notation "K" => PadicAlgCl 2

theorem Reduces.of_near {x y : K} {a : k}
    (h : Reduces π y a) (near : ‖x-y‖ < 1) : Reduces π x a := by
  let z : order K := ⟨x-y,near.le⟩
  have pos := norm_pos_iff.mpr (two_ne_zero : (2:K) ≠ 0)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one pos near
  let b : order K := ⟨(x-y)^n / 2,by
    change ‖(x-y)^n / 2‖ ≤ 1
    rw [norm_div,norm_pow]
    exact (div_le_one pos).mpr hn.le⟩
  have eq : z^n = 2*b := by
    apply Subtype.ext
    change (x-y)^n = (2:K) * ((x-y)^n / 2)
    rw [mul_div_cancel₀ _ two_ne_zero]
  have zero : π z = 0 := by
    by_contra bad
    exact pow_ne_zero n bad (by rw [← map_pow,eq,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul])
  obtain ⟨w,hw,ha⟩ := h
  refine ⟨z+w,?_,by rw [map_add,zero,zero_add,ha]⟩
  change x-y + w.val = x
  rw [hw,sub_add_cancel]

end
end ACSP.Hecke.Wild

namespace ACSP.FiniteIdeles
open NumberField Hecke OddDivision Matrix TwoLines Filter QuadraticForms Arithmetic.FiniteIsometries
noncomputable section
variable {F k W R Ω : Type} [Field F] [NumberField F] [Field k] [CharP k 2]
    [Group W] [CommRing R] [Field Ω] [Algebra R Ω]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {j : W →* Galois F}
    {ρ σ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}
local notation "Rec" => quadraticReciprocity F

theorem OneTateLattice.near (π : order (PadicAlgCl 2) →+* k)
    (h : OneTateLattice τ j σ)
    (cong : ∀ᶠ v in cofinite, AtOdd.degreeOne v →
      ‖(ρ ((Rec).frob v)).val.trace - (σ ((Rec).frob v)).val.trace‖ < 1) :
    OneResidualModel τ j π ρ := by
  obtain ⟨M,model⟩ := h.model π
  refine ⟨M.modRep π,M.modRep_lc π,?_,model⟩
  filter_upwards [cong] with v hv
  exact fun one => (M.reduces π _).1.of_near (hv one)

end
end ACSP.FiniteIdeles
