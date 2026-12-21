import ACSP.IntegralSign
import ACSP.UnitSquareClasses

/-!
# Detecting the determinant square class by a ramified sign

A quadratic character trivial on SL₂ kills all matrices with square
determinant. On integral matrices with integral inverse there are only
two possibilities. Nontriviality on one such matrix determines the sign.
-/
namespace ACSP.ClassSet
open Matrix Sp Sp.Line
noncomputable section
variable {P A T : Type} [Field P] [Group A] [Group T]
    {e : T →* A} {Γ : Subgroup A} {ε : A → Bool} {i : SL P →* T}
    {j : GL (Fin 2) P →* A} {c : Pˣ} {O : Subring P}

theorem Sign.square_det (E : Sign e Γ ε)
    (sl : ∀ g, j (SpecialLinearGroup.toGL (twist c g)) = e (i g))
    (g : GL (Fin 2) P) (sq : IsSquare g.val.det) : ε (j g) = false := by
  obtain ⟨a,h⟩ := (isSquare_iff_exists_sq _).mp sq
  have nz : a ≠ 0 := by
    rintro rfl
    exact (GeneralLinearGroup.det g).ne_zero (by
      rw [GeneralLinearGroup.val_det_apply,h,zero_pow (by decide : 2 ≠ 0)])
  obtain ⟨b,hb⟩ := GeneralLinearGroup.det_surjective (n := Fin 2) (Units.mk0 a nz)
  let z := g * (b^2)⁻¹
  have hz : z.val.det = 1 := by
    have det : GeneralLinearGroup.det g = (Units.mk0 a nz)^2 := Units.ext h
    rw [← GeneralLinearGroup.val_det_apply]
    unfold z
    rw [map_mul,map_inv,map_pow,hb,det,mul_inv_cancel,Units.val_one]
  obtain ⟨x,hx⟩ := (twist c).surjective (⟨z.val,hz⟩ : SL P)
  have eq : j z = e (i x) := by
    have h' : SpecialLinearGroup.toGL (twist c x) = z := by rw [hx]; exact Units.ext rfl
    rw [← h',sl]
  have h' : g = z * (b*b) := by rw [← pow_two]; exact (inv_mul_cancel_right _ _).symm
  rw [h',map_mul,E.mul,eq,E.normOne,map_mul,E.mul,Bool.xor_self,Bool.false_xor]

structure UnitClasses (O : Subring P) where
  d : Pˣ
  unit : d.val ∈ O
  inv : d.inv ∈ O
  ns : ¬IsSquare d.val
  lift : ∀ x : Pˣ, x.val ∈ O → x.inv ∈ O → IsSquare x.val ∨ IsSquare (x.val*d.val)
  closed : ∀ x : P, x^2 ∈ O → x ∈ O

theorem UnitClasses.exists_of_base {L k : Type} [NontriviallyNormedField L] [Field k]
    [ProperSpace L] [CharZero L] {R : Subring L} {ψ : L → kˣ}
    (B : Parameter.Base R ψ) (valuation : ∀ x : L, x ∈ R ∨ x⁻¹ ∈ R) :
    Nonempty (UnitClasses R) := by
  obtain ⟨u,hu,ns,all⟩ := Gauss.two_classes B valuation
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  let d : Lˣ := ⟨u.val,v.val,congrArg Subtype.val hv,by
    rw [mul_comm]; exact congrArg Subtype.val hv⟩
  refine ⟨⟨d,u.property,v.property,ns,?_,?_⟩⟩
  · intro x a b
    exact all ⟨x.val,a⟩ (IsUnit.of_mul_eq_one (⟨x.inv,b⟩ : R) (Subtype.ext x.val_inv))
  intro x h
  rcases valuation x with mem|mem
  · exact mem
  by_cases z : x = 0
  · exact z ▸ R.zero_mem
  simpa [pow_two,mul_assoc,z] using R.mul_mem h mem

namespace UnitClasses
variable (D : UnitClasses O)

include D in
theorem nonsquares {x y : Pˣ} (mx : x.val ∈ O) (ix : x.inv ∈ O)
    (my : y.val ∈ O) (iy : y.inv ∈ O) (nx : ¬ IsSquare x.val) (ny : ¬ IsSquare y.val) :
    IsSquare (x.val * y.val) := by
  have h := ((D.lift x mx ix).resolve_left nx).mul ((D.lift y my iy).resolve_left ny)
  rw [mul_mul_mul_comm,← pow_two] at h
  have hh := h.div (IsSquare.sq D.d.val)
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ D.d.ne_zero)] at hh

theorem decompose {x : Pˣ} (mx : x.val ∈ O) (ix : x.inv ∈ O)
    {b : Bool} (test : b = false ↔ IsSquare x.val) :
    ∃ s : Pˣ, s.inv ∈ O ∧ x.val = s.val^2 * (representative D.d b).val := by
  let y := representative D.d b
  have my : y.val ∈ O := by unfold y representative; split; exact D.unit; exact O.one_mem
  have sq : IsSquare (x.val/y.val) := by
    cases b with
    | false => simpa [y,representative] using test.mp rfl
    | true =>
      have nx : ¬ IsSquare x.val := fun h => (by decide : true ≠ false) (test.mpr h)
      have h := (D.lift x mx ix).resolve_left nx
      have e : x.val / D.d.val = x.val * D.d.val / D.d.val^2 := by field_simp
      change IsSquare (x.val / D.d.val)
      rw [e]
      exact h.div (IsSquare.sq _)
  obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp sq
  have nz : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 2 ≠ 0)] at hs
    exact div_ne_zero x.ne_zero y.ne_zero hs
  refine ⟨Units.mk0 s nz,?_,(div_eq_iff y.ne_zero).mp hs⟩
  change s⁻¹ ∈ O
  apply D.closed
  rw [inv_pow,← hs,inv_div,div_eq_mul_inv]
  exact O.mul_mem my (by rwa [← Units.val_inv_eq_inv_val])

end UnitClasses
end
end ACSP.ClassSet
