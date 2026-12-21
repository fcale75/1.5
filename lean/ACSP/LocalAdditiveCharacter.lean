import ACSP.ResidueOrder
import ACSP.ResidueCharacter

/-!
# Existence of a local character of conductor O

Start with a faithful additive character of the prime subfield.
Extend it to the residue field, then extend from π⁻¹O to P.
The value on π⁻¹ is nontrivial, and every fractional ideal strictly
larger than O contains π⁻¹.
-/
namespace ACSP.Sp.Gauss
open Parameter IsLocalRing
noncomputable section
variable {P k F : Type} [NontriviallyNormedField P] [Field k] [IsAlgClosed k] [Field F]
    {O : Subring P} {π : O} {r : O →+* F}

theorem prime_extension (k : Type) [Field k] [IsAlgClosed k] (F : Type) [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p] (np : (p:k) ≠ 0) :
    ∃ χ : F →+ Additive kˣ, χ 1 ≠ 0 := by
  obtain ⟨χ,inj⟩ := Picard.faithful_residue p np
  let i := ZMod.castHom (dvd_refl p) F
  have := Picard.divisible_units k
  obtain ⟨f,h⟩ := Module.Injective.out i.toAddMonoidHom.toIntLinearMap i.injective χ.toIntLinearMap
  have eq : f (i 1) = χ 1 := h 1
  rw [map_one] at eq
  refine ⟨f.toAddMonoidHom,?_⟩
  intro z
  exact one_ne_zero (inj (eq.symm.trans ((show f 1 = 0 from z).trans χ.map_zero.symm)))

theorem Reduction.inverse (R : Reduction π r) (val : ∀ x : P, x ∈ O ∨ x⁻¹ ∈ O)
    {x : P} (out : x ∉ O) : ∃ y : O, x * y.val = π.val⁻¹ := by
  have ne : x ≠ 0 := fun e => out (e ▸ O.zero_mem)
  let z : O := ⟨x⁻¹,(val x).resolve_left out⟩
  have zero : r z = 0 := by
    by_contra nz
    obtain ⟨y,e⟩ := (R.units _ nz).exists_right_inv
    have eq : x⁻¹*y.val = 1 := congrArg Subtype.val e
    have q := congrArg (x * ·) eq
    rw [mul_inv_cancel_left₀ ne,mul_one] at q
    exact out (q ▸ y.property)
  obtain ⟨y,e⟩ := R.kernel z zero
  have eq : x⁻¹ = π.val*y.val := congrArg Subtype.val e
  refine ⟨y,?_⟩
  apply mul_left_cancel₀ R.nz
  rw [mul_inv_cancel₀ R.nz,mul_left_comm,← eq,mul_inv_cancel₀ ne]

theorem Reduction.extend (R : Reduction π r) (A : Integral O)
    (val : ∀ x : P, x ∈ O ∨ x⁻¹ ∈ O) (half : (2:P)⁻¹ ∈ O)
    (χ : F →+ Additive kˣ) (nt : χ 1 ≠ 0) :
    ∃ ψ : P → kˣ, Base O ψ := by
  let i : O →+ P := (AddMonoidHom.mulLeft π.val⁻¹).comp O.subtype.toAddMonoidHom
  have inj : Function.Injective i := fun _ _ e =>
    Subtype.ext (mul_left_cancel₀ (inv_ne_zero R.nz) e)
  have := Picard.divisible_units k
  obtain ⟨f,h⟩ := Module.Injective.out i.toIntLinearMap inj (χ.comp r.toAddMonoidHom).toIntLinearMap
  let ψ := fun x => (f x).toMul
  have eq (z : O) : ψ (π.val⁻¹ * z.val) = (χ (r z)).toMul := congrArg Additive.toMul (h z)
  refine ⟨ψ,?_,A,?_,?_,half⟩
  · intro x y
    unfold ψ
    rw [map_add]
    rfl
  · intro x hx
    have e := eq (π * ⟨x,hx⟩)
    rw [Subring.coe_mul,inv_mul_cancel_left₀ R.nz,map_mul,R.red,zero_mul,map_zero] at e
    exact e
  intro x hx
  by_contra out
  obtain ⟨y,hy⟩ := R.inverse val out
  have e := eq 1
  rw [Subring.coe_one,mul_one,map_one,← hy,hx _ y.property] at e
  exact nt (Additive.toMul.injective e.symm)

theorem exists_base [CharZero P] [ProperSpace P] (k : Type) [Field k] [IsAlgClosed k]
    [CharP k 2] (A : Integral O) (val : ∀ x : P, x ∈ O ∨ x⁻¹ ∈ O)
    (half : (2:P)⁻¹ ∈ O) : ∃ ψ : P → kˣ, Base O ψ := by
  let _ : CompactSpace O := isCompact_iff_compactSpace.mp A.compact
  let _ := local_ring val
  have := finite_residue A
  let _ := Fintype.ofFinite (ResidueField O)
  obtain ⟨π,R⟩ := principal A val
  obtain ⟨p,cp,n,prime,_⟩ := FiniteField.card' (ResidueField O)
  have : Fact p.Prime := ⟨prime⟩
  have ne : 2 ≠ p := by
    rintro rfl
    have eq : (2:O) * (⟨_,half⟩ : O) = 1 := Subtype.ext (mul_inv_cancel₀ (two_ne_zero : (2:P) ≠ 0))
    have d := congrArg (residue O) eq
    rw [map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul,map_one] at d
    exact zero_ne_one d
  obtain ⟨χ,nt⟩ := prime_extension k (ResidueField O) (CharP.cast_ne_zero_of_ne_of_prime k prime ne)
  exact R.extend A val half χ nt

end
end ACSP.Sp.Gauss
