import ACSP.MilnorPlaneCocycle
import ACSP.MilnorRationalLifts

/-! # The central extension attached to a Milnor K₂ cocycle -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]
variable {R : Type} [Group R] (B : Law K R)
open Kernel.Relations

structure Extension {K R : Type} [Field K] [Group R] (B : Law K R) where
  base : R
  coord : KTwo K

theorem extension_ext {u v : Extension B} (h : u.base = v.base) (k : u.coord = v.coord) : u = v := by
  cases u; cases v; congr

instance : One (Extension B) := ⟨⟨1,0⟩⟩
instance : Mul (Extension B) :=
  ⟨fun x y => ⟨x.base*y.base,x.coord+y.coord-B.c x.base y.base⟩⟩
instance : Inv (Extension B) :=
  ⟨fun x => ⟨x.base⁻¹,B.c x.base⁻¹ x.base - x.coord⟩⟩

theorem coord_mul (x y : Extension B) :
    (x*y).coord = x.coord+y.coord-B.c x.base y.base := rfl

instance : Group (Extension B) where
  mul_assoc x y z := by
    apply extension_ext B (mul_assoc x.base y.base z.base)
    change x.coord + y.coord - B.c x.base y.base + z.coord - B.c (x.base*y.base) z.base =
      x.coord + (y.coord + z.coord - B.c y.base z.base) - B.c x.base (y.base*z.base)
    rw [sub_add_eq_add_sub,sub_sub,B.assoc,add_assoc,← add_sub_assoc,sub_sub]
  one_mul x := by
    apply extension_ext B (one_mul x.base)
    change 0 + x.coord - B.c 1 x.base = x.coord
    rw [B.left,zero_add,sub_zero]
  mul_one x := by
    apply extension_ext B (mul_one x.base)
    change x.coord + 0 - B.c x.base 1 = x.coord
    rw [B.right,add_zero,sub_zero]
  inv_mul_cancel x := by
    apply extension_ext B (inv_mul_cancel x.base)
    change B.c x.base⁻¹ x.base - x.coord + x.coord - B.c x.base⁻¹ x.base = 0
    rw [sub_add_cancel,sub_self]

def Law.proj : Extension B →* R where
  toFun := Extension.base
  map_one' := rfl
  map_mul' _ _ := rfl

def Law.center : Multiplicative (KTwo K) →* Extension B :=
  MonoidHom.mk' (fun z => ⟨1,z.toAdd⟩) (fun x y => by
    apply extension_ext B (one_mul (1:R)).symm
    change x.toAdd + y.toAdd = x.toAdd + y.toAdd - B.c 1 1
    rw [B.left,sub_zero])

theorem Law.central : B.proj.ker ≤ Subgroup.center (Extension B) := by
  intro x h
  change x.base = 1 at h
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply extension_ext B
  · change y.base * x.base = x.base * y.base
    rw [h,mul_one,one_mul]
  rw [coord_mul,coord_mul,h,B.left,B.right,add_comm]

def Law.cover : RationalCover K B.proj where
  surj x := ⟨⟨x,0⟩,rfl⟩
  i := B.center
  exact := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact MonoidHom.mem_ker.mpr rfl
    intro x hx
    exact ⟨Multiplicative.ofAdd x.coord,extension_ext B (show x.base = 1 from hx).symm rfl⟩

def Law.lift : FreeGroup R →* Extension B := FreeGroup.lift (fun x => ⟨x,0⟩)

def Law.read (w : FreeGroup R) := (B.lift w).coord

theorem Law.lift_base (w : FreeGroup R) : (B.lift w).base = value R w :=
  lift_value B.proj (fun x => ⟨x,0⟩) (fun _ => rfl) w

theorem Law.read_mul (u v : FreeGroup R) :
    B.read (u*v) = B.read u + B.read v - B.c (value R u) (value R v) := by
  unfold Law.read
  rw [map_mul,coord_mul,B.lift_base,B.lift_base]

end
end ACSP.Milnor
