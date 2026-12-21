import ACSP.FirstSpaceAutomorphism

/-! # Multipliers of lifts and their action after finite base change -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstSpace
open AlgebraicGeometry CategoryTheory Scheme.Modules TensorProduct Module
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {D : FirstSpace k}
set_option maxHeartbeats 1800000
namespace BaseChange.Operator
variable {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {V : Type} [AddCommGroup V] [Module k V]
    {j : V ≃ₗ[k] D.H1} {U : BaseChange j A} {W : BaseChange j B}
    {J : Type} [Fintype J] [DecidableEq J]

variable (r s t : U.Operator)

def matrix (b : Basis J k V) := LinearMap.toMatrixAlgEquiv (b.baseChange A) r.act

theorem matrix_unit (b : Basis J k V) [IsIso r.m.f] [IsIso r.m.lift] :
    IsUnit (r.matrix b) :=
  r.act_unit.map (LinearMap.toMatrixAlgEquiv (b.baseChange A))

theorem matrix_change (b : Basis J k V) (w : W.Operator) (i : A →ₐ[k] B)
    (u : Map U.space W.space) (over : u.overRing U.P W.P i)
    (triangle : Map.composite U.π u W.π) (sq : Map.square r.m u u w.m) :
    w.matrix b = (r.matrix b).map i := by
  ext p q
  change LinearMap.toMatrix (b.baseChange B) (b.baseChange B) w.act p q =
    i (LinearMap.toMatrix (b.baseChange A) (b.baseChange A) r.act p q)
  rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,Basis.baseChange_apply,
    Basis.baseChange_apply,← ThetaScheme.LinearFamily.repr_map]
  have e := r.specialization w i u over triangle sq (1 ⊗ₜ[k] b q)
  rw [LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,map_one] at e
  rw [e]

theorem matrix_product (line : LineBundle U.space.L)
    (bij : Function.Bijective U.P.sections) (hr : IsIso r.m.lift) (hs : IsIso s.m.lift)
    (ht : IsIso t.m.lift) (e : r.m.f ≫ s.m.f = t.m.f) (b : Basis J k V) :
    ∃ a : Aˣ, r.matrix b * s.matrix b = a.val • t.matrix b := by
  have : IsIso (s.m.above r.m e) := by unfold Map.above; infer_instance
  obtain ⟨a,h⟩ := U.P.ratio line bij (s.m.above r.m e) t.m.lift
  let d : Map U.space U.space := ⟨t.m.f,t.m.over,s.m.above r.m e⟩
  have hd : Map.composite s.m r.m d := ⟨e,rfl⟩
  have eq : r.act * s.act = a.val • t.act := by
    refine LinearMap.ext fun x => U.identify.injective ?_
    change U.identify (r.act (s.act x)) = U.identify (a.val • t.act x)
    rw [U.identify_smul,realize,realize,realize,Map.pull_composite hd]
    have lift : d.pull (U.identify x) = t.m.pull (U.P.action a.val (U.identify x)) := by
      change pullFirstOver t.m.over _ _ _ (s.m.above r.m e) _ =
        pullFirstOver t.m.over _ _ _ t.m.lift (firstMap _ _ _ _)
      rw [t.m.pull_pre,h]
    exact lift.trans (t.m.semilinear _ _ _ t.over a.val _)
  refine ⟨a,?_⟩
  unfold matrix
  rw [← map_mul,eq,_root_.map_smul]

theorem matrix_commutator (b : Basis J k V) (a : Aˣ)
    (e : r.m.f ≫ s.m.f = s.m.f ≫ r.m.f)
    (h : s.m.above r.m e = U.P.multiply a.val ≫ r.m.above s.m rfl) :
    r.matrix b * s.matrix b = a.val • (s.matrix b * r.matrix b) := by
  unfold matrix
  rw [← map_mul,← map_mul,← _root_.map_smul]
  apply congrArg (LinearMap.toMatrixAlgEquiv (b.baseChange A))
  let c : Map U.space U.space := ⟨s.m.f ≫ r.m.f,
    by rw [Category.assoc,r.m.over,s.m.over],r.m.above s.m rfl⟩
  let d : Map U.space U.space := ⟨c.f,c.over,s.m.above r.m e⟩
  have hc : Map.composite r.m s.m c := ⟨rfl,rfl⟩
  have hd : Map.composite s.m r.m d := ⟨e,rfl⟩
  refine LinearMap.ext fun x => ?_
  apply U.identify.injective
  change U.identify (r.act (s.act x)) = U.identify (a.val • s.act (r.act x))
  rw [U.identify_smul,realize,realize,realize,realize,Map.pull_composite hd,
    Map.pull_composite hc]
  have eq : d.pull (U.identify x) = c.pull (U.P.action a.val (U.identify x)) := by
    change pullFirstOver c.over _ _ _ (s.m.above r.m e) _ =
      pullFirstOver c.over _ _ _ c.lift (firstMap _ _ _ _)
    rw [c.pull_pre,h]
  have comm (t : U.Operator) (y : U.space.H1) :
      t.m.pull (U.P.action a.val y) = U.P.action a.val (t.m.pull y) :=
    t.m.semilinear _ _ _ t.over a.val y
  rw [eq,← Map.pull_composite hc,comm r,comm s,Map.pull_composite hc]


end BaseChange.Operator
end
end ACSP.Inversion.ProjectivePair.Cech.FirstSpace
