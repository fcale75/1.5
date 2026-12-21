import ACSP.FirstSpaceUnits

/-! # Commuting automorphisms act projectively on first cohomology -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules TensorProduct
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
set_option maxHeartbeats 3200000
namespace FirstSpace
variable {D : FirstSpace k} {A : Type} [CommRing A] [Algebra k A]

namespace BaseChange.Operator
variable {V : Type} [AddCommGroup V] [Module k V]
    {j : V ≃ₗ[k] D.H1} {U : BaseChange j A}

theorem projective (r s : U.Operator) (line : LineBundle U.space.L)
    (bij : Function.Bijective U.P.sections) (hr : IsIso r.m.lift) (hs : IsIso s.m.lift)
    (e : r.m.f ≫ s.m.f = s.m.f ≫ r.m.f) :
    ∃ a : Aˣ, r.act * s.act = a.val • (s.act * r.act) := by
  have : IsIso (s.m.above r.m e) := by unfold Map.above; infer_instance
  have : IsIso (r.m.above s.m rfl) := by unfold Map.above; infer_instance
  obtain ⟨a,h⟩ := U.P.ratio line bij (s.m.above r.m e) (r.m.above s.m rfl)
  let c : Map U.space U.space := ⟨s.m.f ≫ r.m.f,
    by rw [Category.assoc,r.m.over,s.m.over],r.m.above s.m rfl⟩
  let d : Map U.space U.space := ⟨c.f,c.over,s.m.above r.m e⟩
  have hc : Map.composite r.m s.m c := ⟨rfl,rfl⟩
  have hd : Map.composite s.m r.m d := ⟨e,rfl⟩
  refine ⟨a,LinearMap.ext fun x => ?_⟩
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
end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
