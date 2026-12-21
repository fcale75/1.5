import ACSP.CechPullLinear
import ACSP.CechThetaPull

/-! # Pullback on first cohomology along a square of bundle maps -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules TensorProduct
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
set_option maxHeartbeats 900000

structure FirstSpace (k : Type) [Field k] where
  X : Scheme.{0}
  p : X ⟶ Spec (CommRingCat.of k)
  L : X.Modules
  s : X ⟶ X
  o : X
  D : Atlas X s o
  van : affineAcyclic L

namespace FirstSpace
variable {C D E F : FirstSpace k}

abbrev H1 (C : FirstSpace k) := firstCohomology C.p C.D C.L

structure Map (C D : FirstSpace k) where
  f : D.X ⟶ C.X
  over : f ≫ C.p = D.p
  lift : C.L ⟶ (pushforward f).obj D.L

namespace Map
def pull (a : Map C D) : C.H1 →ₗ[k] D.H1 :=
  pullFirstOver a.over C.D D.D D.van a.lift

def above (a : Map C D) (b : Map D E) {u : E.X ⟶ C.X} (e : b.f ≫ a.f = u) :
    C.L ⟶ (pushforward u).obj E.L :=
  a.lift ≫ (pushforward a.f).map b.lift ≫ (combineImages a.f e).hom.app E.L

def composite (a : Map C D) (b : Map D E) (c : Map C E) : Prop :=
  ∃ e : b.f ≫ a.f = c.f, a.above b e = c.lift

def square (a : Map C D) (b : Map D E) (d : Map C F) (e : Map F E) : Prop :=
  ∃ h : b.f ≫ a.f = e.f ≫ d.f, a.above b h = d.above e rfl

theorem pull_composite {a : Map C D} {b : Map D E} {c : Map C E}
    (h : composite a b c) (v : C.H1) :
    b.pull (a.pull v) = c.pull v := by
  obtain ⟨e,eq⟩ := h
  unfold pull
  rw [pullFirstOver_comp C.D D.D E.D a.over b.over c.over e]
  exact congrArg (fun t => pullFirstOver c.over C.D E.D E.van t v) eq

theorem pull_square {a : Map C D} {b : Map D E} {d : Map C F} {e : Map F E}
    (h : square a b d e) (v : C.H1) :
    b.pull (a.pull v) = e.pull (d.pull v) := by
  obtain ⟨u,eq⟩ := h
  let r : Map C E := ⟨e.f ≫ d.f,by rw [Category.assoc,d.over,e.over],d.above e rfl⟩
  exact (pull_composite (a := a) (b := b) (c := r) ⟨u,eq⟩ v).trans
    (pull_composite (a := d) (b := e) (c := r) ⟨rfl,rfl⟩ v).symm

def vertical (u : C.L ⟶ C.L) : Map C C :=
  ⟨𝟙 C.X,Category.id_comp C.p,u ≫ (pushforwardId C.X).inv.app C.L⟩

theorem pull_vertical (u : C.L ⟶ C.L) (v : C.H1) :
    (vertical (C := C) u).pull v = firstMap C.p C.D u v := by
  change pullFirstOver (Category.id_comp C.p) C.D C.D C.van
    (u ≫ (pushforwardId C.X).inv.app C.L) v = _
  rw [pullFirstOver_identity,Category.assoc,Iso.inv_hom_id_app]
  change firstMap C.p C.D (u ≫ 𝟙 C.L) v = _
  rw [Category.comp_id]

end Map
end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
