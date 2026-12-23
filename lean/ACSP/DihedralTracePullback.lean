import ACSP.DihedralCommonCompletion
import ACSP.PlaneToPair

/-! # Trace and the character on the pullback line

The affine linear part is the inverse of the character on H¹.
Use the trace to detect a nonzero vector on the auxiliary level.
-/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
open Principal
variable {k V Γ : Type} [Field k] [AddCommGroup V] [Module k V] [Group Γ]
variable {R N Z : Type} [Group R] [AddCommGroup N] [Module k N] [AddCommGroup Z]
    [Module k Z] {L : Evaluation k N Z} {A : Action L R} {s u : A.Δ}
    (P : Plane A s u)
    {J : Subgroup Γ} {b : J →* Γ} {ρ : Γ →* V ≃ₗ[k] V} {i : Γ →* A.Δ}

structure IsogenyTrace (A : Action L R) (i : Γ →* A.Δ) (b : J →* Γ)
    (ρ : Γ →* V ≃ₗ[k] V) where
  pull : Z →ₗ[k] V
  trace : V →ₗ[k] Z
  degree : ℕ
  prime_to_char : (degree : k) ≠ 0
  relation : ∀ z, trace (pull z) = (degree : k) • z
  natural : ∀ (g : J) z, ρ g.val (pull z) = pull (A.classes (i (b g)) z)

variable (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]
    [Group.FG A.Δ]

def Plane.chi (i : Γ →* A.Δ) : Hat Γ →* kˣ :=
  (SemidirectProduct.rightHom.comp ((P.completed F).comp (completedInclusion i)))⁻¹

theorem Plane.chi_lc : IsLocallyConstant (P.chi F i) :=
  ((P.locally_constant F).comp_continuous (completed_cont i)).comp
    (fun z : Aff k => z.right⁻¹)

theorem Plane.chi_value (x : Hat Γ) :
    (P.chi F i x).val = (lin (P.completed F (completedInclusion i x)))⁻¹ :=
  Units.val_inv_eq_inv_val _

theorem Plane.chi_rat (g : Γ) : (P.chi F i (inclusion Γ g)).val = P.coeff (i g) := by
  rw [P.chi_value,completed_apply,P.on_rational,P.lin_affine,inv_inv]

namespace IsogenyTrace
variable (H : IsogenyTrace A i b ρ)

def vector := H.pull (L.π P.w)

omit [Group.FG A.Δ] in
theorem injective : Function.Injective H.pull := by
  intro x y h
  exact smul_right_injective Z H.prime_to_char (by dsimp only; rw [← H.relation,← H.relation,h])

omit [Group.FG A.Δ] in
theorem nonzero : H.vector P ≠ 0 :=
  fun h => P.nonzero (H.injective (h.trans (map_zero _).symm))

theorem compare (g : J) :
    ρ g.val (H.vector P) = (P.chi F i (inclusion Γ (b g))).val • H.vector P := by
  rw [vector,H.natural,P.character,map_smul,P.chi_rat]

theorem completed (σ : Hat Γ →* V ≃ₗ[k] V) (lc : IsLocallyConstant σ)
    (rat : ∀ g, σ (inclusion Γ g) = ρ g) (z : Hat J) :
    σ (completedInclusion J.subtype z) (H.vector P) =
      (P.chi F i (completedInclusion b z)).val • H.vector P := by
  have a := (lc.comp_continuous (completed_cont J.subtype)).isOpen_fiber
    (σ (completedInclusion J.subtype z))
  have d := ((P.chi_lc F (i := i)).comp_continuous (completed_cont b)).isOpen_fiber
    (P.chi F i (completedInclusion b z))
  obtain ⟨g,h,e⟩ := (inclusion_dense J).exists_mem_open (a.inter d) ⟨z,rfl,rfl⟩
  change σ (completedInclusion J.subtype (inclusion J g)) = _ at h
  change P.chi F i (completedInclusion b (inclusion J g)) = _ at e
  rw [← h,← e,completed_apply,completed_apply,rat]
  exact H.compare P F g

end IsogenyTrace
end
end ACSP.Arithmetic.Dihedral
