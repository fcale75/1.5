import ACSP.TwoAffineReflections
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # The finite dihedral quotient in affine coordinates

A rotation r(i) adds i. The reflection sr(i) sends x to -x-i.
-/
namespace ACSP.Arithmetic.Dihedral
open Topology Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {C : Type} [Group C] [TopologicalSpace C] {r : ℕ} [Fact r.Prime]
    {κ : C →* ℤˣ}

open DihedralGroup

def slope {n : ℕ} : DihedralGroup n →* ℤˣ :=
  MonoidHom.mk' (fun x => match x with
    | .r _ => 1
    | .sr _ => -1) (by intro x y; cases x <;> cases y <;> simp)

def affine (s : ℤˣ) (a : ZMod r) : DihedralGroup r :=
  if s = 1 then .r a else .sr (-a)

theorem affine_mul (s t : ℤˣ) (a b : ZMod r) :
    affine (s*t) (a + s • b) = affine s a * affine t b := by
  rcases Int.units_eq_one_or s with h | h <;> rcases Int.units_eq_one_or t with j | j <;>
    rw [h,j] <;> simp [affine,Units.smul_def,sub_eq_add_neg,add_comm]

def finiteMap (b : cocycles κ r) : C →* DihedralGroup r :=
  MonoidHom.mk' (fun x => affine (κ x) (b.val x)) (fun x y => by
    rw [map_mul,b.property.1,affine_mul])

theorem slope_map (b : cocycles κ r) (x : C) : slope (finiteMap b x) = κ x := by
  change slope (affine (κ x) (b.val x)) = _
  rcases Int.units_eq_one_or (κ x) with h | h <;> rw [h] <;> simp [affine,slope]

theorem finiteMap_lc (b : cocycles κ r) (lc : IsLocallyConstant κ) :
    IsLocallyConstant (finiteMap b) := by
  have e := b.property.2
  rw [IsLocallyConstant.iff_eventually_eq] at lc e ⊢
  intro x
  filter_upwards [lc x,e x] with y hy ey
  change affine (κ y) (b.val y) = affine (κ x) (b.val x)
  rw [hy,ey]

omit [TopologicalSpace C] in
theorem onto_reflections (q : C →* DihedralGroup r) (x y : C) (a b : ZMod r)
    (hx : q x = .sr a) (hy : q y = .sr b) (eq : a - b = 1) :
    Function.Surjective q := by
  have rot (i : ZMod r) : q ((y*x)^i.val) = .r i := by
    rw [map_pow,map_mul,hx,hy,sr_mul_sr,eq,r_one_pow,ZMod.natCast_zmod_val]
  rintro (i | i)
  · exact ⟨_,rot i⟩
  exact ⟨x*((y*x)^(i-a).val),by rw [map_mul,hx,rot,sr_mul_r,add_sub_cancel]⟩

end
end ACSP.Arithmetic.Dihedral
