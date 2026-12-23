import ACSP.HurwitzFiniteModels

/-!
# Removing the trivial coordinates

If every difference gx − x is fixed, every square fixes x in
characteristic two. In odd characteristic each shear is a square,
so the whole symplectic group fixes x.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


variable {V : Type} [AddCommGroup V] [Module k V]
    (C : CentralQuotient F G) (ρ : G →* V ≃ₗ[k] V)

omit [Fintype F] in
theorem twice_half (two : (2 : F) ≠ 0) (B : M₃) :
    (2 : F)⁻¹ • B + (2 : F)⁻¹ • B = B := by
  rw [← add_smul,← two_mul,mul_inv_cancel₀ two,one_smul]

include C in
theorem fixed_of_differences (x : V)
    (h : ∀ g a, ρ a (ρ g x - x) = ρ g x - x) : ∀ a, ρ a x = x := by
  let U : Subgroup J₃ :=
    { carrier := {g | ρ (C.π g) x = x}
      one_mem' := by simp
      mul_mem' := by
        intro g a hg ha
        change ρ (C.π (g*a)) x = x
        rw [map_mul,map_mul,LinearEquiv.mul_apply,show ρ (C.π a) x = x from ha]
        exact hg
      inv_mem' := by
        intro g hg
        change ρ (C.π g⁻¹) x = x
        apply (ρ (C.π g)).injective
        rw [← LinearEquiv.mul_apply,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]
        exact Eq.symm hg }
  have square (g : J₃) : g*g ∈ U := by
    change ρ (C.π (g*g)) x = x
    rw [map_mul,map_mul,LinearEquiv.mul_apply]
    let a := C.π g
    have d := h a a
    rw [map_sub] at d
    have z : ρ a x + ρ a x = 0 := by
      rw [← two_smul k,show (2 : k) = 0 by simp [CharTwo.two_eq_zero],zero_smul]
    change ρ a (ρ a x) = x
    rw [sub_eq_iff_eq_add.mp d]
    calc
      _ = (ρ a x + ρ a x) - x := by abel
      _ = x := by rw [z,zero_sub,show -x = x by
        apply neg_eq_iff_add_eq_zero.mpr
        rw [← two_smul k,CharTwo.two_eq_zero,zero_smul]]
  have all : U = ⊤ := by
    apply generate_shears
    · intro B sym
      have m := square (upper _ (sym.smul (2 : F)⁻¹))
      rw [← upper_add] at m
      simpa only [twice_half C.two] using m
    intro B sym
    have m := square (lower _ (sym.smul (2 : F)⁻¹))
    rw [lower_add] at m
    simpa only [twice_half C.two] using m
  intro a
  obtain ⟨g,rfl⟩ := C.onto a
  exact show g ∈ U by rw [all]; exact Subgroup.mem_top _


end
end ACSP.Hurwitz.FiniteModel
