import ACSP.SliceDescent

/-!
# The action for a character of conductor O

Rescale the modulation coordinate by the inverse of twice the
square-class parameter. This leaves the translation coordinate
unchanged and gives the standard quadratic multiplier.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
open scoped Matrix
noncomputable section
variable {P k V : Type} [NontriviallyNormedField P] [CharZero P] [Field k]
    [AddCommGroup V] [Module k V] {ψ : P → kˣ} {O : Subring P}

omit [CharZero P] in
theorem change_upper {I : Type} [Fintype I] [DecidableEq I] (c : Pˣ)
    (B : Matrix I I P) (h : B.IsSymm) :
    change c (upper B h) = upper (c.val • B) (h.smul _) := by
  have e (m : Vec I P) : act (change c (upper B h)) m = act (upper (c.val • B) (h.smul _)) m := by
    obtain ⟨u,y,rfl⟩ := Sp.split m
    change act (transfer c (upper B h)) _ = _
    rw [transfer_act,pair,upper_act,pair,upper_act,smul_add,smul_smul,Units.mul_inv,one_smul,
      smul_mulVec]
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  exact fun _ => e _

structure Standard (A : Base O ψ) (ω : GroupSp (Fin 2) P →* Test k (Fin 2) P ≃ₗ[k] Test k (Fin 2) P) :
    Prop where
  cov : Covariant (A.lc 1) ω
  shear : ∀ B : Matrix (Fin 2) (Fin 2) P, ∀ h : B.IsSymm, ∀ f x,
    (ω (upper B h) f).val x = (ψ ((x ⬝ᵥ B *ᵥ x) / 2) : k) * f.val x

open Shear Slices
variable [IsAlgClosed k] [ProperSpace P]
    {D : CharacterData ψ} {ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V} {c : Pˣ}

theorem standard_of_frequency (R : SmallRank D ρ) (A : Base O ψ)
    {x : V} (occ : freq D.add ρ (point c.val (first P)) x) :
    ∃ ω, Standard A ω := by
  obtain ⟨ω,cov,upper_eq⟩ := Jacobi.genuine R A (c := c) occ
  let a := (Base.twice c)⁻¹
  refine ⟨ω.comp (change a).toMonoidHom,?_,?_⟩
  · refine cov.rescale a (lc' := A.lc 1) ?_
    intro z
    change ψ (1*z) = ψ ((Base.twice c).val * (a.val*z))
    rw [← mul_assoc,show (Base.twice c).val * a.val = 1 from Units.mul_inv _]
  intro B h f z
  change (ω (change a (upper B h)) f).val z = _
  rw [change_upper,upper_eq,smul_mulVec,dotProduct_smul,smul_eq_mul]
  have e (w : P) : c.val * (a.val * w) = w/2 := by
    change c.val * ((2*c.val)⁻¹ * w) = w/2
    have nz := c.ne_zero
    field_simp
  rw [e]

end
end ACSP.Sp.Parameter
