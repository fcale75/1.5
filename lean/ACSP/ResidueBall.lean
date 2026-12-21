import ACSP.IntegralExchange
import ACSP.ResidueDatum

/-!
# The enlarged ball as a union of residue classes

Index the translates of the integral ball by the first coordinate
multiplied by the uniformizer and reduced to the residue field.
-/
namespace ACSP.Sp.Gauss
open Matrix Parameter Weil
open scoped Matrix
noncomputable section
variable {P k : Type} [NontriviallyNormedField P] [Field k]
    {O : Subring P} {ψ : P → kˣ} {A : Base O ψ}
    {ω : G P →* Test k (Fin 2) P ≃ₗ[k] Test k (Fin 2) P} {φ : Test k (Fin 2) P}
variable {F : Type} [Field F] {π : O} {r : O →+* F} {ψ₀ : F → kˣ}
    (C : ResidueDatum π r ψ ψ₀)

abbrev uniform := Units.mk0 π.val C.nz

def rep (i : F) : O := (C.surj i).choose

theorem reduction (i : F) : r (rep C i) = i := (C.surj i).choose_spec

def offset (s : Pˣ) (i : F) : Plane P :=
  ![s.val⁻¹ * (rep C i).val,0]

def piece (A : Base O ψ) (φ : Test k (Fin 2) P) (s : Pˣ) (i : F) :=
  op (A.lc 1) (Sum.elim 0 (offset C s i)) φ

theorem piece_val (s : Pˣ) (i : F) (x : Plane P) :
    (piece C A φ s i).val x = φ.val (x - offset C s i) := by
  simp [piece,op,apply_pair]

include C
theorem offset_iff (x : Plane P) (i : F) :
    (∀ j, (x - offset C (uniform C) i) j ∈ O) ↔
      (∃ z : O, z.val = π.val * x 0 ∧ r z = i) ∧ x 1 ∈ O := by
  simp only [Fin.forall_fin_two,Pi.sub_apply,offset,cons_val_zero,cons_val_one,sub_zero]
  apply and_congr_left'
  change x 0 - π.val⁻¹ * (rep C i).val ∈ O ↔ _
  constructor
  · intro h
    let b : O := ⟨_,h⟩
    refine ⟨π*b + rep C i,?_,by rw [map_add,map_mul,C.red,zero_mul,zero_add,reduction]⟩
    rw [Subring.coe_add,Subring.coe_mul]
    change π.val * (x 0 - π.val⁻¹ * (rep C i).val) + (rep C i).val = _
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

theorem piece_on (x : Plane P) (z : O) (hz : z.val = π.val * x 0) (hx : x 1 ∈ O)
    (i : F) :
    (piece C A φ (uniform C) i).val x = if r z = i then 1 else 0 := by
  rw [piece_val]
  split
  · rename_i h
    exact ball.1 _ ((offset_iff C x i).mpr ⟨⟨z,hz,h⟩,hx⟩)
  rename_i h
  apply ball.2
  intro q
  obtain ⟨⟨y,hy,e⟩,_⟩ := (offset_iff C x i).mp q
  exact h ((show y = z from Subtype.ext (hy.trans hz.symm)) ▸ e)

omit [DecidableEq F] in
theorem piece_off (x : Plane P) (hx : ¬integral O (uniform C) x) (i : F) :
    (piece C A φ (uniform C) i).val x = 0 := by
  rw [piece_val]
  apply ball.2
  intro q
  obtain ⟨⟨z,hz,_⟩,mem⟩ := (offset_iff C x i).mp q
  exact hx ((integral_iff _ _ _).mpr ⟨hz ▸ z.property,mem⟩)

end
end ACSP.Sp.Gauss
