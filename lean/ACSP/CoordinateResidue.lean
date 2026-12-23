import ACSP.CoordinateIntegral
import ACSP.GaussObstruction

/-!
# The enlarged ball as a union of residue classes

Index the translates of the integral ball by the chosen coordinate
multiplied by the uniformizer and reduced to the residue field.
-/
namespace ACSP.Sp.Gauss.Coordinate
open Matrix Parameter Weil
open scoped Matrix
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (j : I)
variable {P k : Type} [NontriviallyNormedField P] [Field k]
    {O : Subring P} {ψ : P → kˣ} {A : Base O ψ}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P} {φ : Test k I P}
variable {F : Type} [Field F] {π : O} {r : O →+* F} {ψ₀ : F → kˣ}
    (C : ResidueDatum π r ψ ψ₀)

def offset (s : Pˣ) (i : F) : (I → P) :=
  Pi.single j (s.val⁻¹ * (rep C i).val)

def piece (A : Base O ψ) (φ : Test k I P) (s : Pˣ) (i : F) :=
  op (A.lc 1) (Sum.elim 0 (offset j C s i)) φ

theorem piece_val (s : Pˣ) (i : F) (x : (I → P)) :
    (piece j C A φ s i).val x = φ.val (x - offset j C s i) := by
  simp [piece,op,apply_pair]

include C
omit [Fintype I] in
theorem offset_iff (x : (I → P)) (i : F) :
    (∀ l, (x - offset j C (uniform C) i) l ∈ O) ↔
      (∃ z : O, z.val = π.val * x j ∧ r z = i) ∧ ∀ l, l ≠ j → x l ∈ O := by
  have decomp : (∀ l, (x - offset j C (uniform C) i) l ∈ O) ↔
      x j - π.val⁻¹ * (rep C i).val ∈ O ∧ ∀ l, l ≠ j → x l ∈ O := by
    constructor
    · intro h
      exact ⟨by simpa [offset,uniform] using h j,
        fun l e => by simpa [offset,e] using h l⟩
    rintro ⟨p,q⟩ l
    by_cases e : l = j
    · simpa [e,offset,uniform] using p
    simpa [offset,e] using q l e
  rw [decomp]
  apply and_congr_left'
  constructor
  · intro h
    let b : O := ⟨_,h⟩
    refine ⟨π*b + rep C i,?_,by rw [map_add,map_mul,C.red,zero_mul,zero_add,reduction]⟩
    rw [Subring.coe_add,Subring.coe_mul]
    change π.val * (x j - π.val⁻¹ * (rep C i).val) + (rep C i).val = _
    rw [mul_sub,mul_inv_cancel_left₀ C.nz,sub_add_cancel]
  rintro ⟨z,hz,e⟩
  obtain ⟨b,hb⟩ := C.kernel (z - rep C i) (by rw [map_sub,e,reduction,sub_self])
  have d := congrArg Subtype.val hb
  change z.val - (rep C i).val = π.val * b.val at d
  rw [hz] at d
  have eq := congrArg (π.val⁻¹ * ·) d
  rw [mul_sub,inv_mul_cancel_left₀ C.nz,inv_mul_cancel_left₀ C.nz] at eq
  rw [eq]
  exact b.property

variable [DecidableEq F] (A) (ball : Ball O φ)
include ball

theorem piece_on (x : (I → P)) (z : O) (hz : z.val = π.val * x j) (hx : ∀ l, l ≠ j → x l ∈ O)
    (i : F) :
    (piece j C A φ (uniform C) i).val x = if r z = i then 1 else 0 := by
  rw [piece_val]
  split
  · rename_i h
    exact ball.1 _ ((offset_iff j C x i).mpr ⟨⟨z,hz,h⟩,hx⟩)
  rename_i h
  apply ball.2
  intro q
  obtain ⟨⟨y,hy,e⟩,_⟩ := (offset_iff j C x i).mp q
  exact h ((show y = z from Subtype.ext (hy.trans hz.symm)) ▸ e)

omit [DecidableEq F] in
theorem piece_off (x : (I → P)) (hx : ¬integral j O (uniform C) x) (i : F) :
    (piece j C A φ (uniform C) i).val x = 0 := by
  rw [piece_val]
  apply ball.2
  intro q
  obtain ⟨⟨z,hz,_⟩,mem⟩ := (offset_iff j C x i).mp q
  exact hx ((integral_iff j _ _ _).mpr ⟨hz ▸ z.property,mem⟩)

end
end ACSP.Sp.Gauss.Coordinate

