import ACSP.InversionFixedChart

/-!
# A fixed cohomology class with no fixed representative

For a normalized invariant zero-cochain a, solve (s−1)w = da.
If w+db were fixed, injectivity in degree zero would imply that
a = b−sb. Evaluation at the origin gives 1 = 0.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {L M : X.Modules} {U : X.Opens}
    {α : L ⟶ (Scheme.Modules.pushforward s).obj L}
    {η : M ⟶ (Scheme.Modules.pushforward s).obj M}
    {inv : s ≫ s = 𝟙 X}

variable [CharP k 2] [IsAlgClosed k] [LocallyOfFiniteType p]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    {D : Atlas X s o} (R : Symmetry p M D inv)

omit [IsAlgClosed k] [LocallyOfFiniteType p] in
/-- The class is nonzero, and the obstruction survives every change
of representative. -/
theorem nonboundary (van : indexOne p M D)
    {a : group p M D 0} (unit : evaluation R a = 1)
    {w : group p M D 1} (diff : action R 1 w - w = d p M D 0 a) :
    w ∉ (d p M D 0).range ∧
      ∀ b, action R 1 (w + d p M D 0 b) ≠ w + d p M D 0 b := by
  have all (b : group p M D 0) : action R 1 (w + d p M D 0 b) ≠ w + d p M D 0 b := by
    intro fixed
    rw [map_add,← commute] at fixed
    have eq : a = b - action R 0 b := by
      apply injective p M D van.1
      rw [← diff,map_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (fixed.trans (add_comm _ _))
    have e : evaluation R (action R 0 b) = evaluation R b := R.fixed _
    rw [eq,map_sub,e,sub_self] at unit
    exact zero_ne_one unit
  refine ⟨?_,all⟩
  rintro ⟨b,rfl⟩
  apply all (-b)
  rw [map_neg,add_neg_cancel,map_zero]

theorem inversion (only : OnlyOrigin p s o) (van : indexOne p M D)
    {a : group p M D 0} (fix : action R 0 a = a) (unit : evaluation R a = 1) :
    ∃ w : group p M D 1, d p M D 1 w = 0 ∧ action R 1 w - w = d p M D 0 a ∧
      w ∉ (d p M D 0).range ∧
      ∀ b, action R 1 (w + d p M D 0 b) ≠ w + d p M D 0 b := by
  obtain ⟨w,closed,diff⟩ := ProjectivePair.cocycle (complex R van) only a fix
  exact ⟨w,closed,diff,nonboundary R van unit diff⟩

variable {over : s ≫ p = p} (C : SquareChart η D over) (lin : Linearized η inv)

omit [CharP k 2] [IsAlgClosed k] [LocallyOfFiniteType p] in
theorem origin_cochain (one : C.u = 1) :
    action (C.symmetry lin) 0 (single C.τ) = single C.τ ∧
      evaluation (C.symmetry lin) (single C.τ) = 1 := by
  have h : scale p M D 1 C.τ = C.τ := by rw [scale,map_one,one_smul]
  have f : (C.symmetry lin).act {o} C.τ = C.τ := C.square.trans (by rw [one,one_pow,h])
  refine ⟨by rw [act_single,f],?_⟩
  rw [eval_single]
  have e := fiber_scale C.toBasisAtZero 1
  rw [h,map_one] at e
  exact e

theorem inversion_frame (only : OnlyOrigin p s o) (van : indexOne p M D)
    (one : C.u = 1) :
    ∃ w : group p M D 1, d p M D 1 w = 0 ∧
      action (C.symmetry lin) 1 w - w = d p M D 0 (single C.τ) ∧
      w ∉ (d p M D 0).range ∧
      ∀ b, action (C.symmetry lin) 1 (w + d p M D 0 b) ≠ w + d p M D 0 b :=
  inversion _ only van (origin_cochain C lin one).1 (origin_cochain C lin one).2

end
end ACSP.Inversion.ProjectivePair.Cech
