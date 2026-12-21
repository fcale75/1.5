import ACSP.AffineCompletion

/-! # The distinguished line in the evaluation sequence

The two surface coordinates are defined only up to a character.
The nontrivial shear forces the evaluation line to be the second
coordinate. Rigidification fixes that coordinate pointwise.
-/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
variable {k R M Z : Type} [Field k] [Group R] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] {D : Evaluation k M Z}
variable {A : Action D R} {s u : A.Δ}

structure Plane (A : Action D R) (s u : A.Δ) where
  P : M ≃ₗ[k] k × k
  h : k
  ne : h ≠ 0
  diagonal : ∃ c : k, ∀ w, P (A.middle s w) = c • ((P w).1,-(P w).2)
  shear : ∃ c : k, ∀ w, P (A.middle u w) = c • ((P w).1,(P w).2 + h*(P w).1)

namespace Plane
variable (p : Plane A s u)

def w := p.P.symm (1,0)
def v := p.P.symm (0,1)

theorem pw : p.P p.w = (1,0) := p.P.apply_symm_apply _
theorem pv : p.P p.v = (0,1) := p.P.apply_symm_apply _

theorem distinguished :
    ∃ b : k, b ≠ 0 ∧ p.P (D.ι 1) = (0,b) := by
  let z := p.P (D.ι 1)
  have nz : z ≠ 0 := by
    intro e
    exact one_ne_zero (D.inj (p.P.injective (by rw [map_zero,map_zero]; exact e)))
  obtain ⟨c,hu⟩ := p.shear
  have f := hu (D.ι 1)
  rw [A.rigid] at f
  have a : z.1 = c*z.1 := congrArg Prod.fst f
  have b : z.2 = c*(z.2 + p.h*z.1) := congrArg Prod.snd f
  have zero : z.1 = 0 := by
    by_contra n
    have one : c = 1 := mul_right_cancel₀ n (a.symm.trans (one_mul _).symm)
    rw [one,one_mul] at b
    exact mul_ne_zero p.ne n (add_left_cancel (b.symm.trans (add_zero _).symm))
  refine ⟨z.2,fun e => nz (Prod.ext zero e),Prod.ext zero rfl⟩

theorem fixed (g : A.Δ) : A.middle g p.v = p.v := by
  obtain ⟨b,nb,e⟩ := p.distinguished
  have h : b • p.v = D.ι 1 := by
    apply p.P.injective
    rw [map_smul,p.pv,e]
    simp
  apply smul_right_injective M nb
  change b • A.middle g p.v = b • p.v
  rw [← map_smul,h,A.rigid]

theorem nonzero : D.π p.w ≠ 0 := by
  intro e
  obtain ⟨b,_,h⟩ := p.distinguished
  have m : p.w ∈ D.ι.range := D.exact ▸ (LinearMap.mem_ker.mpr e)
  obtain ⟨a,ha⟩ := m
  have eq : a • D.ι 1 = p.w := by rw [← map_smul,smul_eq_mul,mul_one,ha]
  have t := congrArg p.P eq
  rw [map_smul,h,p.pw] at t
  simpa using congrArg Prod.fst t

theorem decompose (x : M) : x = (p.P x).1 • p.w + (p.P x).2 • p.v := by
  apply p.P.injective
  rw [map_add,map_smul,map_smul,p.pw,p.pv]
  ext <;> simp

theorem on_axis : D.π p.v = 0 := by
  obtain ⟨b,nb,h⟩ := p.distinguished
  have e := p.decompose (D.ι 1)
  rw [h] at e
  have j := congrArg D.π e
  simp only [D.kill,map_smul,zero_smul,zero_add] at j
  exact (smul_eq_zero.mp j.symm).resolve_left nb

def coeff (g : A.Δ) := (p.P (A.middle g p.w)).1
def lower (g : A.Δ) := (p.P (A.middle g p.w)).2

theorem column (g : A.Δ) :
    A.middle g p.w = p.coeff g • p.w + p.lower g • p.v :=
  p.decompose _

theorem character (g : A.Δ) :
    A.classes g (D.π p.w) = p.coeff g • D.π p.w := by
  rw [← A.over,p.column,map_add,map_smul,map_smul,p.on_axis,smul_zero,add_zero]

theorem coeff_ne (g : A.Δ) : p.coeff g ≠ 0 := by
  intro h
  have e := p.character g
  rw [h,zero_smul] at e
  exact p.nonzero ((A.classes g).injective (e.trans (map_zero _).symm))

end Plane
end
end ACSP.Arithmetic.Dihedral
