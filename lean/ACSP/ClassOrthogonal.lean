import ACSP.ClassMassPositive
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Orthogonal projection onto a finite-dimensional subspace of automorphic forms -/
namespace ACSP.ClassSet
open Filter Topology Weil Picard DoubleCoset
noncomputable section
variable {A K X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Field K] [CharZero K] [AddCommGroup X] [Module K X]
    {Γ : Subgroup A} {π : A →* X ≃ₗ[K] X}
local notation "R" => regular A K

variable (M : Occurrence Γ π)
local notation "τ" => Shear.restrict (regular A K) M.M M.stable

namespace Occurrence
variable (D : ClassData Γ) (e : K ≃+* ℂ)
local notation "pair" => D.innerValue e

def against (z : M.M) : M.M →ₗ[K] K where
  toFun x := pair x.val z.val
  map_add' _ _ := D.innerValue_add e _ _ _
  map_smul' _ _ := D.innerValue_smul e _ _ _

def rightKernel (x : M.M) : Submodule K M.M where
  carrier := {y | pair x.val y.val = 0}
  zero_mem' := by
    change D.mean K (ClassData.product e x.val 0) = 0
    have h : ClassData.product e x.val 0 = 0 := by
      funext a
      simp [ClassData.product]
    rw [h,map_zero]
  add_mem' := by
    intro y z hy hz
    exact (D.innerValue_add_right e x.val y.val z.val).trans
      ((congrArg₂ (· + ·) hy hz).trans (zero_add _))
  smul_mem' := by
    intro r y hy
    exact (D.innerValue_smul_right e r x.val y.val).trans
      ((congrArg (_ • ·) hy).trans (smul_zero _))

theorem remove_projection (W : Submodule K M.M) [FiniteDimensional K W] (y : M.M) :
    ∃ z ∈ W, ∀ w ∈ W, M.against D e w (y-z) = 0 := by
  let : Module.Free K W := Module.Free.of_divisionRing K W
  let b := Module.finBasis K W
  let T : M.M →ₗ[K] W := b.equivFun.symm.toLinearMap.comp
    (LinearMap.pi fun i => M.against D e (b i).val)
  have orth (x : M.M) (hx : T x = 0) : ∀ w ∈ W, M.against D e w x = 0 := by
    have h : (fun i => M.against D e (b i).val x) = 0 :=
      b.equivFun.symm.injective (hx.trans (map_zero _).symm)
    have le : ⊤ ≤ (M.rightKernel D e x).comap W.subtype := by
      rw [← b.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun h i
    exact fun w hw => le (show (⟨w,hw⟩ : W) ∈ ⊤ from Submodule.mem_top)
  have inj : Function.Injective (T.comp W.subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w h
    have mem : w.val.val ∈ ClassData.forms Γ K := ⟨M.left _ w.val.property,M.smooth _ w.val.property⟩
    exact Subtype.ext (Subtype.ext
      (D.innerValue_definite e mem (orth w.val h w.val w.property)))
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective inj (T y)
  exact ⟨z.val,z.property,orth _ ((map_sub T y z.val).trans (sub_eq_zero.mpr hz.symm))⟩

end Occurrence

end
end ACSP.ClassSet

