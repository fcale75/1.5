import ACSP.ThetaFixedDual
import Mathlib.LinearAlgebra.Dual.Defs

/-! An additive map reversing the multiplier and carrying the lattice
onto itself determines a bilinear form, unique up to scalar. -/
namespace ACSP.Theta
open Module
noncomputable section
variable {M k Y : Type} [AddCommGroup M] [Field k] [AddCommGroup Y] [Module k Y]
    {W : M → Y ≃ₗ[k] Y} {a : M → M → kˣ} {L : Set M} {φ : Y}

structure ReversePhase (a : M → M → kˣ) (L : Set M) (B : M →+ M) : Prop where
  swap : ∀ m n, a (B n) (B m) = a m n
  onto : Set.image B L = L

variable {B : M →+ M}

def transposeAlong (W : M → Y ≃ₗ[k] Y) (B : M →+ M) (m : M) :
    Dual k Y ≃ₗ[k] Dual k Y := (W (B m)).dualMap

theorem ReversePhase.law (b : ReversePhase a L B) (w : Law a W) :
    Law a (transposeAlong W B) where
  zero f := by
    ext y
    change f (W (B 0) y) = f y
    rw [map_zero,w.zero]
  mul m n f := by
    ext y
    change f (W (B n) (W (B m) y)) = (a m n : k) • f (W (B (m+n)) y)
    rw [w.mul,b.swap,map_smul,map_add,add_comm (B n)]

theorem ReversePhase.pairing (b : ReversePhase a L B) (w : Law a W)
    (sep : Separates a L) (h : Fixed L W φ) (nz : φ ≠ 0) (cy : Cyclic W φ) :
    ∃ F : Y →ₗ[k] Dual k Y, F φ φ = 1 ∧ Intertwines W (transposeAlong W B) F ∧
      ∀ G : Y →ₗ[k] Dual k Y, Intertwines W (transposeAlong W B) G → G = G φ φ • F := by
  obtain ⟨f,hf,inv⟩ := fixed_dual w sep h nz cy
  have fixed : Fixed L (transposeAlong W B) f := by
    intro l hl
    exact LinearMap.ext (inv (B l) (b.onto ▸ (Set.mem_image_of_mem B hl)))
  obtain ⟨F,⟨val,inter⟩,_⟩ := extend w (b.law w) sep h nz cy fixed
  have norm : F φ φ = 1 := by rw [val,hf]
  refine ⟨F,norm,inter,fun G hg => ?_⟩
  have mul : Intertwines W (transposeAlong W B) (G φ φ • F) := by
    intro m x
    rw [LinearMap.smul_apply,inter,LinearMap.smul_apply,map_smul]
  have fix (T : Y →ₗ[k] Dual k Y) (ht : Intertwines W (transposeAlong W B) T) :
      ∀ l ∈ L, ∀ y, T φ (W l y) = T φ y := by
    intro l hl y
    rw [← b.onto] at hl
    obtain ⟨m,hm,rfl⟩ := hl
    change transposeAlong W B m (T φ) y = _
    rw [← ht,h _ hm]
  apply unique cy hg mul
  apply fixed_dual_ext w sep h nz cy (fix G hg) (fix _ mul)
  rw [LinearMap.smul_apply,LinearMap.smul_apply,norm,smul_eq_mul,mul_one]

end
end ACSP.Theta
