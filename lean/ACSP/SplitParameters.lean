import ACSP.SquareClasses
import ACSP.PadicCharacter
import ACSP.SpecialPerfect
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

/-!
# Parameters at the auxiliary split prime

For fixed t and coefficient field choose one character for all
places above t, and one finite list covering the square classes.
-/
namespace ACSP.OddDivision
open Picard Matrix

variable {k : Type} [Field k] {t ℓ : ℕ} [Fact t.Prime]

structure Parameters (k : Type) [Field k] (t : ℕ) [Fact t.Prime] where
  ψ : ℚ_[t] → kˣ
  ψ₀ : ZMod t → kˣ
  cond : Conductor (O := PadicInt.subring t) (t : PadicInt.subring t) PadicInt.toZMod ψ ψ₀
  c : Finset ℚ_[t]
  nz : ∀ x ∈ c, x ≠ 0
  reps : ∀ b : ℚ_[t], b ≠ 0 → ∃ x ∈ c, ∃ s : ℚ_[t], s ≠ 0 ∧ b = x * s^2

theorem parameters [IsAlgClosed k] [CharP k ℓ] (ne : ℓ ≠ t) :
    Nonempty (Parameters k t) := by
  obtain ⟨ψ,ψ₀,h⟩ := padic_conductor (CharP.cast_ne_zero_of_ne_of_prime k (Fact.out : t.Prime) ne)
  obtain ⟨c,nz,reps⟩ := LocalPower.square_classes ℚ_[t]
  exact ⟨ψ,ψ₀,h,c,nz,reps⟩

noncomputable def Parameters.D (d : Parameters k t) := padic_data d.cond

theorem Parameters.cover (d : Parameters k t) (b : ℚ_[t]) (nb : b ≠ 0) :
    ∃ x : d.c, ∃ s : ℚ_[t], s ≠ 0 ∧ b = x.val * s^2 := by
  obtain ⟨x,hx,s,hs,e⟩ := d.reps b nb
  exact ⟨⟨x,hx⟩,s,hs,e⟩

theorem two_invertible (ht : 3 < t) : NeZero (2 : ZMod t) := by
  have h := CharP.cast_ne_zero_of_ne_of_prime (ZMod t) Nat.prime_two
    (show t ≠ 2 by omega)
  exact ⟨by simpa using h⟩

theorem axis_simple {P : Type*} [Field P] [CharZero P] :
    IsSimpleGroup (SpecialLinearGroup (Fin 2) P ⧸
      Subgroup.center (SpecialLinearGroup (Fin 2) P)) :=
  ProjectiveSpecialLinearGroup.rank_two_simple' (F := P) ⟨2,two_ne_zero,by norm_num⟩

end ACSP.OddDivision
