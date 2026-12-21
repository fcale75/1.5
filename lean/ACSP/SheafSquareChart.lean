import ACSP.SheafFiber

/-!
# Inversion on the chart trivializing the square root

The coordinates of the squared frame transform by u². Evaluation on
this chart is fixed since the point is fixed and u · s(u) = 1.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {M : X.Modules}
    {φ : M ⟶ (Scheme.Modules.pushforward s).obj M}
    {D : Atlas X s o} {over : s ≫ p = p} {inv : s ≫ s = 𝟙 X}

structure SquareChart (φ : M ⟶ (Scheme.Modules.pushforward s).obj M)
    (D : Atlas X s o) (over : s ≫ p = p) extends BasisAtZero p M D where
  u : Γ(X,D.U o)
  norm : u * (chartMap D).hom u = 1
  square : actOn φ over (region_stable D {o}) τ = scale p M D (u^2) τ

variable (B : SquareChart φ D over)

theorem eval_chart (a : Γ(X,D.U o)) :
    (Spec.preimage B.point).hom ((chartMap D).hom a) = (Spec.preimage B.point).hom a := by
  have eq : chartMap D ≫ Spec.preimage B.point = Spec.preimage B.point := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage]
    apply (cancel_mono (D.affine o).fromSpec).mp
    rw [Category.assoc,chart_spec,← Category.assoc,B.fixed]
  exact congrArg (fun g : Γ(X,D.U o) ⟶ CommRingCat.of k => g.hom a) eq

theorem eval_square : (Spec.preimage B.point).hom (B.u ^ 2) = 1 := by
  have h := congrArg (Spec.preimage B.point).hom B.norm
  rw [map_mul,eval_chart,map_one] at h
  rw [pow_two,map_mul,h]

theorem eval_fixed (x : term p M D {o}) :
    fiber B.toBasisAtZero (actOn φ over (region_stable D {o}) x) = fiber B.toBasisAtZero x := by
  obtain ⟨a,rfl⟩ := B.basis.surjective x
  rw [act_scale,B.square,scale_mul,fiber_scale,fiber_scale,map_mul,eval_chart,eval_square,mul_one]

variable [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))]

def SquareChart.symmetry (B : SquareChart φ D over) (lin : Linearized φ inv) :
    Symmetry p M D inv :=
  Cech.symmetry φ D over lin (fiber B.toBasisAtZero) (eval_fixed B)

def SquareChart.frame (B : SquareChart φ D over) (lin : Linearized φ inv) :
    LocalFrame (B.symmetry lin) where
  σ := chartMap D
  over := chart_spec D
  u := B.u
  norm := B.norm
  origin := B.point
  fixed := B.fixed
  τ := B.τ
  semi := act_scale φ D over
  square := B.square
  eval := fiber_scale B.toBasisAtZero

end
end ACSP.Inversion.ProjectivePair.Cech
