import ACSP.InversionGeometricComplex

/-!
# A local frame of the square root

If inversion acts on a local frame by u, it acts on its square by u².
The cochain with coefficient u in that squared frame is fixed since
u · s(u) = 1. Its value is one in the chosen rigidification.
-/
namespace ACSP.Inversion.ProjectivePair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    {D : Atlas X s o} {inv : s ≫ s = 𝟙 X}
    {L : Cochains k D inv}

/-- The extension by zero here is a zero-cochain. It has only one
nonzero component, the component indexed by the origin. -/
structure Frame (L : Cochains k D inv) where
  σ : Γ(X,D.U o) ⟶ Γ(X,D.U o)
  over : Spec.map σ ≫ (D.affine o).fromSpec = (D.affine o).fromSpec ≫ s
  u : Γ(X,D.U o)
  norm : u * σ.hom u = 1
  origin : Spec (CommRingCat.of k) ⟶ Spec Γ(X,D.U o)
  fixed : (origin ≫ (D.affine o).fromSpec) ≫ s = origin ≫ (D.affine o).fromSpec
  extend : Γ(X,D.U o) → L.C 0
  act : ∀ f, L.s 0 (extend f) = extend (u ^ 2 * σ.hom f)
  eval : ∀ f, L.ev (extend f) = (Spec.preimage origin).hom f

variable (R : Frame L)

theorem frame_fixed : L.s 0 (R.extend R.u) = R.extend R.u := by
  rw [R.act,pow_two,mul_assoc,R.norm,mul_one]

theorem frame_unit [CharP k 2] : L.ev (R.extend R.u) = 1 := by
  have eq : R.σ ≫ Spec.preimage R.origin = Spec.preimage R.origin := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage]
    apply (cancel_mono (D.affine o).fromSpec).mp
    rw [Category.assoc,R.over,← Category.assoc,R.fixed]
  let f := (Spec.preimage R.origin).hom
  have val : f (R.σ.hom R.u) = f R.u :=
    congrArg (fun g : Γ(X,D.U o) ⟶ CommRingCat.of k => g.hom R.u) eq
  have sq : (f R.u) ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg (fun a => f R.u * a) val.symm).trans
      ((map_mul f _ _).symm.trans ((congrArg f R.norm).trans (map_one f)))
  rw [R.eval]
  exact (sq_eq_one_iff.mp sq).elim id (fun e => e.trans (CharTwo.neg_eq _))

variable [CharP k 2] [IsAlgClosed k] [LocallyOfFiniteType p]

/-- The invariant local product generates a line. Its scalar multiples
suffice for the inversion witness. -/
def Frame.square (R : Frame L) (only : OnlyOrigin p s o) : (L.cover only).Square where
  L := k
  s := LinearMap.id
  inv _ := rfl
  fiber := LinearMap.id
  rigid _ := rfl
  mul := LinearMap.toSpanSingleton k _ (LinearMap.toSpanSingleton k (L.C 0) (R.extend R.u))
  symm x y := by
    change x • y • R.extend R.u = y • x • R.extend R.u
    rw [smul_comm]
  act x y := by
    change L.s 0 (x • y • R.extend R.u) = x • y • R.extend R.u
    rw [map_smul,map_smul,frame_fixed]
  point x y := by
    change L.ev (x • y • R.extend R.u) = x * y
    rw [map_smul,map_smul,frame_unit,smul_eq_mul,smul_eq_mul,mul_one]
  τ := 1
  one := rfl

end
end ACSP.Inversion.ProjectivePair
