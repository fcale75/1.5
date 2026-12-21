import ACSP.ThetaSections

/-!
# Theta action of an automorphism on the points over a test ring

For a unit of the integral endomorphism ring the same congruence
works on points over both tensor factors, even with nilpotents.
-/
namespace ACSP.Inversion
open Module TensorProduct
noncomputable section
variable {k R T K U L V M O : Type} [Field k] [CommRing R] [Algebra k R]
    [Group T] [Group K] [Group U] [Group L] [Group V] [Group M] [Ring O]
    {E : ThetaExtension R T K} {E' : ThetaExtension (R ⊗[k] R) U L}
    {E'' : ThetaExtension (R ⊗[k] (R ⊗[k] R)) V M}

structure ThetaExtension.Automorphism (E : ThetaExtension R T K) (c : ℕ) (g : Oˣ) where
  points : Type
  [group : AddCommGroup points]
  ev : O →+* AddMonoid.End points
  ι : K ↪ points
  kill : ∀ x, (2^c : ℕ) • ι x = 0
  act : T →* T
  fix : ∀ r, act (E.scalar r) = E.scalar r
  over : ∀ x, ι (E.q (act x)) = ev g.val (ι (E.q x))

attribute [instance] ThetaExtension.Automorphism.group
variable {g : Oˣ} {c : ℕ}

def ThetaExtension.Automorphism.congruence (u : E.Automorphism c g)
    (level : ∃ x : O, g.val = 1 + (2^c : ℕ) • x) : E.Congruence c where
  points := u.points
  ι := u.ι
  kill := u.kill
  g := u.ev g.val
  level := by
    obtain ⟨x,e⟩ := level
    exact ⟨u.ev x,by rw [e,map_add,map_one,map_nsmul]⟩
  act := u.act
  fix := u.fix
  over := u.over

namespace ThetaBaseChange.Sections
variable {J W : Type} [Fintype J] [DecidableEq J] [AddCommGroup W] [Module k W]
    {H : ThetaBaseChange E E' E''}

structure GeometricAction (D : H.Sections J) (c : ℕ) (g : Oˣ) (b : Basis J k W)
    (f : Module.End k W) where
  u : E.Automorphism c g
  v : E'.Automorphism c g
  compat : ∀ i x, H.pull i (u.act x) = v.act (H.pull i x)
  cov : ∀ x, (LinearMap.toMatrixAlgEquiv b f).map (algebraMap k R) * D.ρ x =
    D.ρ (u.act x) * (LinearMap.toMatrixAlgEquiv b f).map (algebraMap k R)

def GeometricAction.action {D : H.Sections J} {b : Basis J k W} {f : Module.End k W}
    (a : D.GeometricAction c g b f) (level : ∃ x : O, g.val = 1 + (2^c : ℕ) • x) :
    D.Action c b f where
  u := a.u.congruence level
  v := a.v.congruence level
  compat := a.compat
  cov := a.cov

end ThetaBaseChange.Sections
end
end ACSP.Inversion
