import ACSP.SphericalFrobenius
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Traces on inertia and the polynomial of a Frobenius lift

Both the exponential of monodromy on inertia and the unipotent
part removed by Frobenius semisimplification act by 1 + U, where U
is nilpotent and commutes with the remaining factor. -/
namespace ACSP.LocalInertia
open Matrix
open scoped Matrix
noncomputable section
variable {k L : Type} [Field k] [Field L]
local notation "M" => Matrix (Fin 2) (Fin 2) k
local notation "G" => GL (Fin 2) k

theorem commute_unipotent_trace {A U : M} (comm : Commute A U) (nil : IsNilpotent U) :
    (A * (1 + U)).trace = A.trace := by
  rw [mul_add,mul_one,trace_add,
    (isNilpotent_trace_of_isNilpotent (comm.isNilpotent_mul_left nil)).eq_zero,add_zero]

theorem unipotent_det {U : M} (nil : IsNilpotent U) :
    (1 + U).det = 1 := by
  have h : IsNilpotent U.det := by
    obtain ⟨n,hn⟩ := nil
    exact ⟨n,by rw [← det_pow,hn,det_zero]⟩
  have e : (1+U).det = 1 + U.trace + U.det := by
    simp [det_fin_two,trace,Fin.sum_univ_two]
    ring
  rw [e,(isNilpotent_trace_of_isNilpotent nil).eq_zero,h.eq_zero,add_zero,add_zero]

theorem commute_unipotent_polynomial {A U : M} (comm : Commute A U) (nil : IsNilpotent U) :
    (A * (1 + U)).charpoly = A.charpoly := by
  rw [charpoly_fin_two,charpoly_fin_two A,commute_unipotent_trace comm nil,det_mul,
    unipotent_det nil,mul_one]

def dualTwo : (G) →* (G) where
  toFun g := ⟨(g⁻¹).valᵀ,g.valᵀ,by rw [← transpose_mul,Units.mul_inv,transpose_one],
    by rw [← transpose_mul,Units.inv_mul,transpose_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by simp [transpose_mul])

theorem dualTwo_twice (g : G) : dualTwo (dualTwo g) = g :=
  Units.ext (transpose_transpose _)

theorem dualTwo_one (g : G) : dualTwo g = 1 ↔ g = 1 := by
  constructor
  · intro h
    rw [← dualTwo_twice g,h,map_one]
  exact fun e => by rw [e,map_one]

theorem dualTwo_trace {Γ : Type} [Group Γ] (ρ : Γ →* G) (g : Γ) :
    (dualTwo (ρ g)).val.trace = (ρ g⁻¹).val.trace := by
  rw [map_inv]
  exact trace_transpose _

theorem dualTwo_polynomial {Γ : Type} [Group Γ] (ρ : Γ →* G) (g : Γ) :
    (dualTwo (ρ g)).val.charpoly = (ρ g⁻¹).val.charpoly := by
  rw [map_inv]
  exact charpoly_transpose _

theorem dualTwo_continuous [TopologicalSpace k] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (ρ : Γ →* G)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j)) :
    ∀ i j, Continuous (fun g => (dualTwo (ρ g)).val i j) := by
  intro i j
  have h : (fun g => (dualTwo (ρ g)).val i j) = fun g => (ρ g⁻¹).val j i := by
    funext g
    rw [map_inv]
    rfl
  rw [h]
  exact (ct j i).comp continuous_inv

end
end ACSP.LocalInertia
