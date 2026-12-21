import ACSP.IntegralRowPairing

/-! # Rational isometries preserving the integral lattice -/
namespace ACSP.Arithmetic.IntegralRows
open Hermitian Hermitian.QuaternionModel Module ShortCover
noncomputable section
variable {F D I L : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [AddCommGroup L]
    (B : QuaternionModel F D) (d : I → Fˣ) (u : L →ₗ[ℤ] (I → D))
local notation "H" => B.hermitian d
local notation "b" => Pi.basisFun D I

local notation "S" => isometries (pairing B d u)
variable (t : I → L) (ht : ∀ i : I, u (t i) = Pi.basisFun D I i)

include ht in
theorem compose (g h : S) :
    (extend B d u t g).comp (extend B d u t h) = extend B d u t (g*h) := by
  apply IntegralRows.ext u (fun i => ⟨t i,ht i⟩)
  intro z
  simp only [LinearMap.comp_apply,extend_apply B d u t ht]
  rfl

include ht in
theorem identity : extend B d u t 1 = LinearMap.id := by
  apply IntegralRows.ext u (fun i => ⟨t i,ht i⟩)
  intro z
  rw [extend_apply B d u t ht]
  rfl

def lift : S →* (H).group where
  toFun g := ⟨LinearEquiv.ofLinearMap (extend B d u t g) (extend B d u t g⁻¹)
    (by rw [compose B d u t ht,mul_inv_cancel,identity B d u t ht])
    (by rw [compose B d u t ht,inv_mul_cancel,identity B d u t ht]),
    extend_preserves B d u t ht g⟩
  map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective (identity B d u t ht))
  map_mul' g h := Subtype.ext (LinearEquiv.toLinearMap_injective (compose B d u t ht g h).symm)

theorem lift_apply (g : S) (x : L) :
    (lift B d u t ht g).val (u x) = u (g.val x) := extend_apply B d u t ht g x

variable (inj : Function.Injective u)
omit [DecidableEq I] in
include inj in
theorem restrict (g : (H).group) (a : ∀ x, ∃ y, g.val (u x) = u y)
    (c : ∀ x, ∃ y, g.val.symm (u x) = u y) :
    ∃ h : S, ∀ x, g.val (u x) = u (h.val x) := by
  choose r hr using a
  choose s hs using c
  let e : L ≃ₗ[ℤ] L :=
    { toFun := r
      invFun := s
      left_inv := fun x => inj (by rw [← hs,← hr,LinearEquiv.symm_apply_apply])
      right_inv := fun x => inj (by rw [← hr,← hs,LinearEquiv.apply_symm_apply])
      map_add' := fun x y => inj (by rw [← hr,map_add,map_add,map_add,hr,hr])
      map_smul' := fun n x => inj (by
        change u (r (n • x)) = u (n • r x)
        rw [← hr,map_zsmul,map_zsmul,map_zsmul,hr]) }
  refine ⟨⟨e,?_⟩,hr⟩
  intro x y
  change (H).h (u (r x)) (u (r y)) = (H).h (u x) (u y)
  rw [← hr,← hr]
  exact g.property _ _

include inj in
theorem range_iff (g : (H).group) :
    g ∈ (lift B d u t ht).range ↔ (∀ x, ∃ y, g.val (u x) = u y) ∧
      ∀ x, ∃ y, g.val.symm (u x) = u y := by
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨fun x => ⟨_,lift_apply B d u t ht k x⟩,fun x => ⟨k.val.symm x,?_⟩⟩
    rw [LinearEquiv.symm_apply_eq,lift_apply,LinearEquiv.apply_symm_apply]
  rintro ⟨a,c⟩
  obtain ⟨k,hk⟩ := restrict B d u inj g a c
  refine ⟨k,Subtype.ext (LinearEquiv.toLinearMap_injective ?_)⟩
  apply IntegralRows.ext u (fun i => ⟨t i,ht i⟩)
  exact fun z => (lift_apply B d u t ht k z).trans (hk z).symm

end
end ACSP.Arithmetic.IntegralRows
