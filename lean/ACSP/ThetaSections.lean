import ACSP.ThetaBaseChange
import ACSP.SymmetricBundles

/-!
# Sections over the two test rings

The level condition is imposed on the abelian variety, before
passage to the theta group. A map of the form 1 + 2^c u fixes
any point killed by 2^c, including the universal points.
-/
namespace ACSP.Inversion
open TensorProduct Module HamiltonCurve
noncomputable section
variable {k R T K U L V M : Type} [Field k] [CommRing R] [Algebra k R]
    [Group T] [Group K] [Group U] [Group L] [Group V] [Group M]
    {E : ThetaExtension R T K} {F : ThetaExtension (R ⊗[k] R) U L}
    {G : ThetaExtension (R ⊗[k] (R ⊗[k] R)) V M}

structure ThetaExtension.Congruence (E : ThetaExtension R T K) (c : ℕ) where
  points : Type
  [group : AddCommGroup points]
  ι : K ↪ points
  kill : ∀ x, (2^c : ℕ) • ι x = 0
  g : AddMonoid.End points
  level : ∃ u : AddMonoid.End points, g = 1 + (2^c : ℕ) • u
  act : T →* T
  fix : ∀ r, act (E.scalar r) = E.scalar r
  over : ∀ x, ι (E.q (act x)) = g (ι (E.q x))

attribute [instance] ThetaExtension.Congruence.group

def ThetaExtension.Congruence.symmetry {c : ℕ} (u : E.Congruence c) : E.OverIdentity :=
  E.ofCongruence u.act u.fix c u.g u.level u.ι u.kill u.over

namespace ThetaBaseChange

variable {J W : Type} [Fintype J] [DecidableEq J] [AddCommGroup W] [Module k W]
    {H : ThetaBaseChange E F G}

structure Sections (H : ThetaBaseChange E F G) (J : Type) [Fintype J] [DecidableEq J] where
  ρ : T →* Matrix J J R
  σ : U →* Matrix J J (R ⊗[k] R)
  pull : ∀ i x, σ (H.pull i x) = (ρ x).map i
  scalar : ∀ r, σ (F.scalar r) = r.val • 1

namespace Sections
variable (D : H.Sections J)

structure Action (D : H.Sections J) (c : ℕ) (b : Basis J k W) (g : Module.End k W) where
  u : E.Congruence c
  v : F.Congruence c
  compat : ∀ i x, H.pull i (u.act x) = v.act (H.pull i x)
  cov : ∀ x, (LinearMap.toMatrixAlgEquiv b g).map (algebraMap k R) * D.ρ x =
    D.ρ (u.act x) * (LinearMap.toMatrixAlgEquiv b g).map (algebraMap k R)

variable {Ω : PolarizationDuality k R} {P : UniversalTheta Ω E F}

def weight (same : P.base = H.pull) : P.WeightOne J where
  ρ := D.ρ
  σ := D.σ
  pull i x := by rw [same,D.pull]
  scalar := D.scalar

def Action.symmetry {D : H.Sections J} {c : ℕ} {b : Basis J k W} {g : Module.End k W}
    (a : D.Action c b g) (same : P.base = H.pull) :
    (D.weight same).Symmetry b g where
  u := a.u.symmetry
  v := a.v.symmetry
  compat i x := by rw [same]; exact a.compat i x
  cov := a.cov

end Sections
end ThetaBaseChange
end
end ACSP.Inversion
