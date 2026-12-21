import ACSP.FirstSpaceBaseChange

/-! # Operators over a test algebra and specialization along algebra maps -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules TensorProduct
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
set_option maxHeartbeats 900000

namespace FirstSpace
variable {C D E : FirstSpace k}
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
variable {V : Type} [AddCommGroup V] [Module k V]
    {j : V ≃ₗ[k] C.H1}

namespace BaseChange
variable {U : BaseChange j A} {W : BaseChange j B}

structure Operator (U : BaseChange j A) where
  m : Map U.space U.space
  over : m.overRing U.P U.P (AlgHom.id k A)

namespace Operator
variable (r : Operator U)

def act : Module.End A (A ⊗[k] V) where
  toFun x := U.identify.symm (r.m.pull (U.identify x))
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    apply U.identify.injective
    change U.identify (U.identify.symm (r.m.pull (U.identify (a • x)))) =
      U.identify (a • U.identify.symm (r.m.pull (U.identify x)))
    rw [U.identify_smul,U.identify_smul,U.identify.apply_symm_apply,
      U.identify.apply_symm_apply]
    exact r.m.semilinear _ _ _ r.over a _

theorem realize (x : A ⊗[k] V) :
    U.identify (r.act x) = r.m.pull (U.identify x) :=
  U.identify.apply_symm_apply _

theorem product (s t : Operator U) (h : Map.composite s.m r.m t.m) :
    t.act = r.act * s.act := by
  apply LinearMap.ext
  intro x
  apply U.identify.injective
  rw [Module.End.mul_apply,realize,realize,realize,Map.pull_composite h]

theorem scalar (a : A) (h : r.m = Map.vertical (C := U.space) (U.P.multiply a)) :
    r.act = a • 1 := by
  apply LinearMap.ext
  intro x
  apply U.identify.injective
  change U.identify (r.act x) = U.identify (a • x)
  rw [realize,h,Map.pull_vertical,identify_smul]
  rfl

theorem specialization (s : Operator W) (i : A →ₐ[k] B) (u : Map U.space W.space)
    (over : u.overRing U.P W.P i) (triangle : Map.composite U.π u W.π)
    (square : Map.square r.m u u s.m) (x : A ⊗[k] V) :
    s.act (i.toLinearMap.rTensor V x) = i.toLinearMap.rTensor V (r.act x) := by
  have natural (v : A ⊗[k] V) :
      u.pull (U.identify v) = W.identify (i.toLinearMap.rTensor V v) :=
    U.P.comparison_natural U.π j W.P W.π i u over triangle v
  apply W.identify.injective
  rw [s.realize,← natural,← natural,r.realize,Map.pull_square square]

theorem extend (q : Module.End k V) (b : Map C C)
    (real : ∀ x, j (q x) = b.pull (j x))
    (sq : Map.square b U.π U.π r.m) : r.act = q.baseChange A := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul a v =>
    apply U.identify.injective
    rw [realize,LinearMap.baseChange_tmul]
    change r.m.pull (U.P.comparison U.π j _) = U.P.comparison U.π j _
    rw [Coefficients.comparison_tmul,Coefficients.comparison_tmul,
      r.m.semilinear _ _ _ r.over,real,Map.pull_square sq]
    rfl

theorem intertwine (s t : Operator U) (q : Module.End k V) (b : Map C C)
    (real : ∀ x, j (q x) = b.pull (j x))
    (sq : Map.square b U.π U.π r.m)
    (cov : Map.square s.m r.m r.m t.m) (x : A ⊗[k] V) :
    q.baseChange A (s.act x) = t.act (q.baseChange A x) := by
  rw [← r.extend q b real sq]
  apply U.identify.injective
  rw [realize,realize,realize,realize,Map.pull_square cov]

end Operator
end BaseChange
end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
