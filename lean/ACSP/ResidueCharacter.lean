import ACSP.DiagonalCharacter
import ACSP.SliceModel
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Extending a character of the residue field

Algebraic closure gives both a primitive t-th root of unity and
divisibility of the multiplicative group. Thus the character defined
on π⁻¹ O extends additively to the entire field. Smoothness follows
from its being trivial on the open subgroup O.
-/
namespace ACSP.Picard
open Filter Topology

section
variable {k : Type*} [Field k] [IsAlgClosed k]

theorem divisible_units (k : Type*) [Field k] [IsAlgClosed k] :
    Module.Injective ℤ (Additive kˣ) := by
  let d : DivisibleBy (Additive kˣ) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn a
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : k) (Nat.pos_of_ne_zero hn)
    have nx : x ≠ 0 := fun h => a.toMul.ne_zero (hx.symm.trans (by rw [h,zero_pow hn]))
    refine ⟨Additive.ofMul (Units.mk0 x nx),?_⟩
    apply Additive.toMul.injective
    exact Units.ext (by change ((Units.mk0 x nx ^ n : kˣ) : k) = _; simpa using hx))
  let _ := AddGroup.divisibleByIntOfDivisibleByNat (Additive kˣ)
  exact (Module.Baer.of_divisible _).injective

theorem faithful_residue (t : ℕ) (tk : (t:k) ≠ 0) :
    ∃ χ : ZMod t →+ Additive kˣ, Function.Injective χ := by
  let _ : NeZero (t:k) := ⟨tk⟩
  have nt : t ≠ 0 := by rintro rfl; simp at tk
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k t
  let u := (hζ.isUnit nt).unit
  have prim : IsPrimitiveRoot u t := IsPrimitiveRoot.coe_units_iff.mp hζ
  let f := (Subgroup.zpowers u).subtype.toAdditive
  refine ⟨f.comp prim.zmodEquivZPowers.toAddMonoidHom,?_⟩
  intro x y eq
  apply prim.zmodEquivZPowers.injective
  apply Additive.toMul.injective
  exact Subtype.ext (congrArg Additive.toMul eq)

end

universe u
variable {P k : Type u} [Field P] [Field k] [IsAlgClosed k]
    {O : Subring P} {t : ℕ} {π : O}

theorem extend_character (nz : π.val ≠ 0) (r : O →+* ZMod t) (χ : ZMod t →+ Additive kˣ) :
    ∃ ψ : P →+ Additive kˣ, ∀ z : O, ψ (π.val⁻¹ * z.val) = χ (r z) := by
  let i : O →+ P := (AddMonoidHom.mulLeft π.val⁻¹).comp O.subtype.toAddMonoidHom
  have inj : Function.Injective i := fun _ _ h =>
    Subtype.ext (mul_left_cancel₀ (inv_ne_zero nz) h)
  have := divisible_units k
  obtain ⟨ψ,hψ⟩ := Module.Injective.out i.toIntLinearMap inj
    (χ.comp r.toAddMonoidHom).toIntLinearMap
  exact ⟨ψ.toAddMonoidHom,hψ⟩

end ACSP.Picard
