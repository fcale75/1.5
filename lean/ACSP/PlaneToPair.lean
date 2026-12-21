import ACSP.AffineLinearSign

/-! # From the cohomology plane to two reflections on the congruence kernel -/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
variable {k R M Z : Type} [Field k] [Group R] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] {D : Evaluation k M Z}
variable {A : Action D R} {s u : A.Δ}
namespace Plane
variable (p : Plane A s u)

variable (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]
    [Group.FG A.Δ]

def completed : Hat A.Δ →* Aff k := (affine_extension F p.affine).choose

theorem locally_constant : IsLocallyConstant (p.completed F) :=
  (affine_extension F p.affine).choose_spec.1

theorem on_rational (x : A.Δ) : p.completed F (inclusion A.Δ x) = p.affine x :=
  (affine_extension F p.affine).choose_spec.2 x

theorem on_classes (x : A.Δ) :
    lin (p.completed F (inclusion A.Δ x)) • A.classes x (D.π p.w) = D.π p.w := by
  rw [p.on_rational,p.lin_affine,p.character,inv_smul_smul₀ (p.coeff_ne x)]

variable {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    (j : C →* Hat A.Δ) (cj : Continuous j)

include cj in
theorem pair_of_commuting {H J : Subgroup C}
    (bound : Nat.card (Kernel.Ab C) ∣ 2)
    (central₀ : ∀ x ∈ H, Commute (j x) (inclusion A.Δ s))
    (central₁ : ∀ x ∈ J, Commute (j x) (inclusion A.Δ (u*s)))
    (nontrivial₀ : ∃ x ∈ H, lin (p.completed F (j x)) ≠ 1)
    (nontrivial₁ : ∃ x ∈ J, lin (p.completed F (j x)) ≠ 1) :
    ∃ κ : C →* ℤˣ, IsLocallyConstant κ ∧ Nonempty (Pair κ H J k) := by
  let f := (p.completed F).comp j
  have lc : IsLocallyConstant f := (p.locally_constant F).comp_continuous cj
  obtain ⟨κ,lk,act,negative⟩ := affine_sign bound f lc
  have comm (x : C) (t : A.Δ) (h : Commute (j x) (inclusion A.Δ t))
      (minus : lin (p.affine t) = -1) :
      shift (f x) + κ x • shift (p.affine t) = shift (p.affine t) - shift (f x) := by
    have e := (h.map (p.completed F)).eq
    rw [p.on_rational] at e
    have eq := congrArg shift e
    rw [shift_mul,shift_mul,minus,neg_one_mul,← sub_eq_add_neg] at eq
    rw [act]
    exact eq
  obtain ⟨a,ha,na⟩ := nontrivial₀
  obtain ⟨b,hb,nb⟩ := nontrivial₁
  refine ⟨κ,lk,⟨{
    a := shift ∘ f
    lc := lc.comp shift
    mul := fun x y => by simp only [Function.comp_apply,map_mul,shift_mul,act]
    u := shift (p.affine s)
    v := shift (p.affine (u*s))
    ne := by rw [p.first.2,p.second.2]; exact p.ne
    first := fun x hx => comm x s (central₀ x hx) p.first.1
    second := fun x hx => comm x (u*s) (central₁ x hx) p.second.1
    sign₀ := ⟨a,ha,negative a na⟩
    sign₁ := ⟨b,hb,negative b nb⟩ }⟩⟩

end Plane
end
end ACSP.Arithmetic.Dihedral
