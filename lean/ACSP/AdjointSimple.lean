import ACSP.SimilitudeLie

/-! # Rational simplicity of the adjoint Lie algebra -/
namespace ACSP.Picard.Sim.Infinitesimal
open Matrix Shear
open scoped Matrix
noncomputable section
variable {K : Type} [Field K] [CharZero K]
local notation "M" => Matrix (Fin 3) (Fin 3) K
variable [StarRing K] (H : GL (Fin 3) K) (h : H.valᴴ = H.val)
    (w : K) (hw : star w = -w) (nz : w ≠ 0)

def central (X : M) : Prop := ∀ Y, similitude H Y → Y * X = X * Y

/-- The quotient by the center is nonabelian and has no proper nonzero
ideals, even among additive subgroups invariant under the Lie bracket. -/
def SimpleAdjoint : Prop :=
  (∃ X Y, similitude H X ∧ similitude H Y ∧ ¬ central H (X * Y - Y * X)) ∧
  ∀ S : AddSubgroup (M), (∀ A ∈ S, similitude H A) →
    (∀ X, similitude H X → ∀ A ∈ S, X * A - A * X ∈ S) →
    (∃ A ∈ S, ¬ central H A) →
    ∀ X, similitude H X → ∃ A ∈ S, central H (X - A)

include h hw nz in
theorem nonabelian :
    ∃ X Y, similitude H X ∧ similitude H Y ∧ ¬ central H (X * Y - Y * X) := by
  have ex : ∃ A, special H A ∧ A ≠ 0 := by
    obtain ⟨Y,Z,y,z,e⟩ := split_special H h w hw nz _
      (trace_single_eq_of_ne (0:Fin 3) 1 1 (by decide))
    by_cases u : Y = 0
    · refine ⟨Z,z,fun v => ?_⟩
      have eq := congrArg (fun T : M => T 0 1) e
      simp [u,v] at eq
    exact ⟨Y,y,u⟩
  obtain ⟨A,a,ne⟩ := ex
  have nc : ¬ ∀ X, similitude H X → X * A = A * X := by
    rw [← project_center H h w hw nz,project_fixed _ a.1]
    exact ne
  push Not at nc
  obtain ⟨X,x,u⟩ := nc
  refine ⟨X,A,x,special_similitude H a,fun c => u ?_⟩
  have z := (project_center H h w hw nz _).mpr c
  rw [project_fixed _ (by rw [trace_sub,trace_mul_comm,sub_self])] at z
  exact sub_eq_zero.mp z

include h hw nz in
theorem adjoint_simple : SimpleAdjoint H := by
  refine ⟨nonabelian H h w hw nz,?_⟩
  rintro S sub closed ⟨A,a,ne⟩ X x
  let I := S.map (project (K := K)).toAddMonoidHom
  have le : ∀ Z ∈ I, special H Z := by
    rintro _ ⟨Z,z,rfl⟩
    exact project_special H (sub Z z)
  have st : ∀ Y, special H Y → ∀ Z ∈ I, Y * Z - Z * Y ∈ I := by
    rintro Y y _ ⟨Z,z,rfl⟩
    refine ⟨_,closed Y (special_similitude H y) Z z,?_⟩
    exact (project_bracket Y Z).trans (by rw [project_fixed _ y.1]; rfl)
  have ex : ∃ Z ∈ I, Z ≠ 0 := ⟨project A,⟨A,a,rfl⟩,fun e =>
    ne ((project_center H h w hw nz A).mp e)⟩
  obtain ⟨Z,z,e⟩ := simple_special H h w hw nz I le st ex _ (project_special H x)
  refine ⟨Z,z,(project_center H h w hw nz _).mp ?_⟩
  rw [map_sub,sub_eq_zero]
  exact e.symm

end
end ACSP.Picard.Sim.Infinitesimal
