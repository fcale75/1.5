import ACSP.CechInversion

/-! # A zero-cochain supported on the one origin chart -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules)
    (D : Atlas X s o)

theorem singleton_le : region D {o} ≤ D.U o :=
  iInf_le (fun i : ({o} : Finset X) => D.U i.val) ⟨o,Finset.mem_singleton_self _⟩

def scale (a : Γ(X,D.U o)) (x : term p M D {o}) : term p M D {o} :=
  X.presheaf.map (homOfLE (singleton_le D)).op a • x

theorem scale_mul (a b : Γ(X,D.U o)) (x : term p M D {o}) :
    scale p M D a (scale p M D b x) = scale p M D (a*b) x := by
  simp only [scale,map_mul,mul_smul]

variable [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))]
    {p M D} {inv : s ≫ s = 𝟙 X} (R : Symmetry p M D inv)

structure LocalFrame where
  σ : Γ(X,D.U o) ⟶ Γ(X,D.U o)
  over : Spec.map σ ≫ (D.affine o).fromSpec = (D.affine o).fromSpec ≫ s
  u : Γ(X,D.U o)
  norm : u * σ.hom u = 1
  origin : Spec (CommRingCat.of k) ⟶ Spec Γ(X,D.U o)
  fixed : (origin ≫ (D.affine o).fromSpec) ≫ s = origin ≫ (D.affine o).fromSpec
  τ : term p M D {o}
  semi : ∀ a x, R.act {o} (scale p M D a x) = scale p M D (σ.hom a) (R.act {o} x)
  square : R.act {o} τ = scale p M D (u^2) τ
  eval : ∀ a, R.ev (scale p M D a τ) = (Spec.preimage origin).hom a

variable {R}

def single (x : term p M D {o}) : group p M D 0 :=
  fun J => if h : J = originIndex D then
    (show term p M D J.val from h.symm ▸ (show term p M D (originIndex D).val from x)) else 0

theorem act_single (x : term p M D {o}) :
    action R 0 (single x) = single (R.act {o} x) := by
  funext J
  change R.act J.val (single x J) = single (R.act {o} x) J
  by_cases h : J = originIndex D
  · subst J
    simp [single,originIndex]
    rfl
  · simp [single,h]

theorem eval_single (x : term p M D {o}) : evaluation R (single x) = R.ev x := by
  change R.ev (single x (originIndex D)) = _
  simp [single]

variable [CharP k 2]

def frame (T : LocalFrame R) (van : indexOne p M D) : Frame (complex R van) where
  σ := T.σ
  over := T.over
  u := T.u
  norm := T.norm
  origin := T.origin
  fixed := T.fixed
  extend a := single (scale p M D a T.τ)
  act a := by
    change action R 0 (single (scale p M D a T.τ)) = _
    rw [act_single,T.semi,T.square,scale_mul,mul_comm]
  eval a := (eval_single _).trans (T.eval a)

end
end ACSP.Inversion.ProjectivePair.Cech
