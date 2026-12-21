import ACSP.ResidueOrder
import ACSP.LiftResidueSquare
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The two square classes of units

The valuation ring is the norm ball. Reduction detects squares
of units by the square-lifting lemma. Over the finite residue
field two nonsquares have square product.
-/
namespace ACSP.Sp.Gauss
open Parameter IsLocalRing
noncomputable section
variable {P k : Type} [NontriviallyNormedField P] [Field k]
    {O : Subring P} {ψ : P → kˣ} (A : Base O ψ)
    (val : ∀ x : P, x ∈ O ∨ x⁻¹ ∈ O)

include A val in
theorem norm_ball [ProperSpace P] (x : P) : x ∈ O ↔ ‖x‖ ≤ 1 := by
  refine ⟨A.integral.bounded _,fun h => ?_⟩
  by_contra hx
  have nx : x ≠ 0 := fun e => hx (e ▸ O.zero_mem)
  let y : O := ⟨x⁻¹,(val x).resolve_left hx⟩
  let _ := local_ring val
  let _ : CompactSpace O := isCompact_iff_compactSpace.mp A.integral.compact
  have z : residue O y = 0 := by
    by_contra e
    obtain ⟨z,hz⟩ := ((residue_ne_zero_iff_isUnit y).mp e).exists_right_inv
    have q : x⁻¹ * z.val = 1 := congrArg Subtype.val hz
    have eq := congrArg (x * ·) q
    rw [mul_inv_cancel_left₀ nx,mul_one] at eq
    exact hx (eq ▸ z.property)
  have e : ‖x⁻¹‖ < 1 := contracts A.integral z
  rw [norm_inv,inv_lt_one₀ (norm_pos_iff.mpr nx)] at e
  exact h.not_gt e

variable [IsLocalRing O]

include A val in
theorem reduce_square [ProperSpace P] [CharZero P] {x : O} (u : IsUnit x) :
    IsSquare x.val ↔ IsSquare (residue O x) := by
  let _ : CompactSpace O := isCompact_iff_compactSpace.mp A.integral.compact
  have two : IsUnit (2:O) := IsUnit.of_mul_eq_one (⟨_,A.half⟩ : O)
    (Subtype.ext (mul_inv_cancel₀ (two_ne_zero : (2:P) ≠ 0)))
  refine ⟨?_,Balls.lift_square (norm_ball A val) two u⟩
  intro h
  obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp h
  have m : y ∈ O := by
    apply (norm_ball A val _).mpr
    by_contra! e
    have b := A.integral.bounded _ x.property
    rw [hy,norm_pow] at b
    exact b.not_gt (one_lt_pow₀ e (by decide))
  have s : IsSquare x := (isSquare_iff_exists_sq _).mpr ⟨⟨_,m⟩,Subtype.ext hy⟩
  exact s.map (residue O)

omit [IsLocalRing O] in
include A val in
theorem two_classes [ProperSpace P] [CharZero P] :
    ∃ u : O, IsUnit u ∧ ¬IsSquare u.val ∧
      ∀ x : O, IsUnit x → IsSquare x.val ∨ IsSquare (x.val * u.val) := by
  classical
  let _ := local_ring val
  let _ : CompactSpace O := isCompact_iff_compactSpace.mp A.integral.compact
  have := finite_residue A.integral
  let _ := Fintype.ofFinite (ResidueField O)
  obtain ⟨a,na⟩ := FiniteField.exists_nonsquare (Reduction.odd (residue O) A)
  obtain ⟨u,rfl⟩ := residue_surjective a
  have nu : residue O u ≠ 0 := fun e => na (e ▸ IsSquare.zero)
  have hu := (residue_ne_zero_iff_isUnit u).mp nu
  refine ⟨u,hu,mt (reduce_square A val hu).mp na,fun x hx => ?_⟩
  by_cases h : IsSquare x.val
  · exact Or.inl h
  have nx := (residue_ne_zero_iff_isUnit x).mpr hx
  apply Or.inr
  apply (reduce_square A val (hx.mul hu)).mpr
  rw [map_mul,← quadraticChar_one_iff_isSquare (mul_ne_zero nx nu),map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr na,
    quadraticChar_neg_one_iff_not_isSquare.mpr (mt (reduce_square A val hx).mpr h)]
  norm_num

end
end ACSP.Sp.Gauss
