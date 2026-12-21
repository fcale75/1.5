import ACSP.InertiaComparison
import ACSP.NormReciprocity
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-! # The 2-adic cyclotomic character used on norm characters -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum IsUltrametricDist
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2

theorem root_norm {L : Type} [NormedField L] {n : ℕ} {x : L} (hx : x ^ 2 ^ n = 1) :
    ‖x‖ = 1 := by
  induction n generalizing x with
  | zero => simp only [pow_zero,pow_one] at hx; rw [hx,norm_one]
  | succ n ih =>
    rw [pow_succ',pow_mul] at hx
    have sq := ih hx
    rw [norm_pow,sq_eq_one_iff] at sq
    exact sq.resolve_right (by have := norm_nonneg x; linarith)

theorem root_separation {L : Type} [NormedField L] [IsUltrametricDist L]
    (unit : ‖(2:L)‖ = 1) {n : ℕ} {x y : L}
    (hx : x ^ 2 ^ n = 1) (hy : y ^ 2 ^ n = 1) (near : ‖x-y‖ < 1) : x = y := by
  induction n generalizing x y with
  | zero =>
    simp only [pow_zero,pow_one] at hx hy
    exact hx.trans hy.symm
  | succ n ih =>
    have small : ‖x^2-y^2‖ < 1 := by
      rw [sq_sub_sq,norm_mul]
      have le : ‖x+y‖ ≤ 1 := (norm_add_le_max _ _).trans
        (max_le (root_norm hx).le (root_norm hy).le)
      exact (mul_le_of_le_one_left (norm_nonneg _) le).trans_lt near
    have size := root_norm hx
    rw [pow_succ',pow_mul] at hx hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ih hx hy small) with h|h
    · exact h
    rw [← neg_eq_iff_eq_neg.mpr h,sub_neg_eq_add,← two_mul,norm_mul,unit,size,one_mul] at near
    exact False.elim (lt_irrefl _ near)

def cyclo (F : Type) [Field F] : Galois F →* ℤ_[2]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure F) 2).comp
    (MulSemiringAction.toRingAut (Galois F) (AlgebraicClosure F))

def cyclo₂ (F : Type) [Field F] : Galois F →* K₂ˣ :=
  (Units.map ((algebraMap ℚ_[2] K₂).comp PadicInt.Coe.ringHom).toMonoidHom).comp (cyclo F)

omit [NumberField F] in
theorem cyclo_continuous : Continuous (fun g : Galois F => (cyclo₂ F g).val) := by
  have h : Continuous (fun g : Galois F => (cyclo F g).val) :=
    Units.continuous_val.comp (cyclotomicCharacter.continuous 2 F (AlgebraicClosure F))
  exact (continuous_algebraMap ℚ_[2] K₂).comp (continuous_subtype_val.comp h)

theorem cyclo_value (g : Galois F) (a : ℕ)
    (h : ∀ n : ℕ, ∀ x : AlgebraicClosure F, x ^ 2 ^ n = 1 → g x = x ^ a) :
    (cyclo₂ F g).val = a := by
  have c : (cyclo F g).val = (a : ℤ_[2]) := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) (2 ^ n)
    have e : x ^ ((cyclo F g).val.toZModPow n).val = x ^ a :=
      (cyclotomicCharacter.spec 2
        (MulSemiringAction.toRingAut (Galois F) (AlgebraicClosure F) g) x hx.pow_eq_one).symm.trans
          (h n x hx.pow_eq_one)
    rw [map_natCast]
    apply ZMod.val_injective
    apply hx.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [e,ZMod.val_natCast]
    exact (pow_mod_orderOf x a).symm.trans (by rw [hx.eq_orderOf])
  change algebraMap ℚ_[2] K₂ ((cyclo F g).val : ℚ_[2]) = _
  rw [c,PadicInt.coe_natCast,map_natCast]
end
end ACSP.FiniteIdeles
