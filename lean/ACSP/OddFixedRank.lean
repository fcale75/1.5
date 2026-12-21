import ACSP.OddMatrixReduction

/-! # Fixed dimensions of two-dimensional representations of a finite group of odd order -/
namespace ACSP.Hecke.Wild
open Matrix OddDivision Module
noncomputable section
local notation "K" => PadicAlgCl 2
local notation "O" => order (PadicAlgCl 2)
variable {k H : Type} [Field k] [Group H] {π : order (PadicAlgCl 2) →+* k}

def columns (ρ : H →* GL (Fin 2) k) : Representation k H (Fin 2 → k) where
  toFun g := toLin' (ρ g).val
  map_one' := by rw [map_one,Units.val_one,toLin'_one]; rfl
  map_mul' g h := by rw [map_mul,Units.val_mul,toLin'_mul]; rfl

theorem full_columns (ρ : H →* GL (Fin 2) k) :
    finrank k (columns ρ).invariants = 2 ↔ ∀ g, ρ g = 1 := by
  have dim : finrank k (Fin 2 → k) = 2 := by rw [finrank_pi,Fintype.card_fin]
  constructor
  · intro h g
    have e := Submodule.eq_top_of_finrank_eq (h.trans dim.symm)
    apply Units.ext
    rw [Units.val_one]
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [one_mulVec]
    exact (Representation.mem_invariants _ (Pi.single i 1)).mp (by rw [e]; trivial) g
  intro h
  have e : (columns ρ).invariants = ⊤ := by
    apply top_unique
    intro x _ g
    change (ρ g).val *ᵥ x = x
    rw [h,Units.val_one,one_mulVec]
  rw [e,finrank_top,dim]

theorem sum_columns [Fintype H] (ρ : H →* GL (Fin 2) k) (nz : (Nat.card H : k) ≠ 0) :
    ∑ g : H, (ρ g).val.trace = (Nat.card H : k) * (finrank k (columns ρ).invariants : k) := by
  let _ := invertibleOfNonzero nz
  apply mul_left_cancel₀ (inv_ne_zero nz)
  rw [inv_mul_cancel_left₀ nz]
  have h := Representation.card_inv_mul_sum_char_eq_finrank (columns ρ)
  simpa only [Representation.character,columns,MonoidHom.coe_mk,OneHom.coe_mk,
    Matrix.trace_toLin'_eq] using h

variable [CharP k 2]

theorem fixed_rank_reduction [Fintype H] (odd : Odd (Nat.card H))
    (ρ : H →* GL (Fin 2) K) (φ : H →* GL (Fin 2) k)
    (eq : ∀ g, ReducesPolynomial π (ρ g) (φ g)) :
    finrank K (columns ρ).invariants = finrank k (columns φ).invariants := by
  have nz : (Nat.card H : k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k 2,← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr odd
  have nk : (Nat.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr odd.pos.ne'
  choose t ht hφ using fun g => (eq g).1
  have sum : ∑ g, t g = (Nat.card H : O) * (finrank K (columns ρ).invariants : O) := by
    apply (order K).subtype_injective
    simp only [map_sum,map_mul,map_natCast,Subring.subtype_apply,ht]
    exact sum_columns ρ nk
  have parity := congrArg π sum
  rw [map_sum,map_mul,map_natCast,map_natCast] at parity
  simp only [hφ,sum_columns φ nz] at parity
  have e := mul_left_cancel₀ nz parity
  have all : finrank K (columns ρ).invariants = 2 ↔ finrank k (columns φ).invariants = 2 := by
    rw [full_columns,full_columns]
    have torsion {A : Type} [Group A] (f : H →* A) (g : H) :
        f g ^ Nat.card H = 1 := by rw [← _root_.map_pow,pow_card_eq_one',map_one]
    exact ⟨fun h g => (eq g).reduce_identity odd (torsion φ g) (h g),
      fun h g => (eq g).lift_identity odd (torsion ρ g) (h g)⟩
  have le := (columns ρ).invariants.finrank_le
  have le' := (columns φ).invariants.finrank_le
  rw [finrank_pi,Fintype.card_fin] at le le'
  generalize finrank K (columns ρ).invariants = a at *
  generalize finrank k (columns φ).invariants = b at *
  interval_cases a <;> interval_cases b <;> first | rfl | omega | simp at e

end
end ACSP.Hecke.Wild
