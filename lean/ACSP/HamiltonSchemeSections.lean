import ACSP.ThetaKernelAction
import ACSP.HamiltonIntegralSections

/-! # The two theta actions from the same finite group scheme -/

namespace ACSP.Inversion
open Module TensorProduct
noncomputable section
variable {k R T K U L V M O : Type} [Field k] [CommRing R] [Algebra k R]
    [Group T] [Group K] [Group U] [Group L] [Group V] [Group M] [Ring O]
    {E : ThetaExtension R T K} {E' : ThetaExtension (R ⊗[k] R) U L}
    {E'' : ThetaExtension (R ⊗[k] (R ⊗[k] R)) V M}

namespace ThetaBaseChange.Sections
variable {J W : Type} [Fintype J] [DecidableEq J] [AddCommGroup W] [Module k W]
    {H : ThetaBaseChange E E' E''}

variable {g : Oˣ}
structure SchemeAction (D : H.Sections J) (Δ : R →ₐ[k] (R ⊗[k] R)) (g : Oˣ) (b : Basis J k W)
    (f : Module.End k W) where
  u : ThetaExtension.SchemeAction Δ E g
  v : ThetaExtension.SchemeAction Δ E' g
  compat : ∀ i x, H.pull i (u.act x) = v.act (H.pull i x)
  cov : ∀ x, (LinearMap.toMatrixAlgEquiv b f).map (algebraMap k R) * D.ρ x =
    D.ρ (u.act x) * (LinearMap.toMatrixAlgEquiv b f).map (algebraMap k R)


variable [FiniteDimensional k R] [CharP k 2] [IsAlgClosed k]
    {Δ : R →ₐ[k] (R ⊗[k] R)}

def SchemeAction.geometric {D : H.Sections J} {b : Basis J k W} {f : Module.End k W}
    (a : D.SchemeAction Δ g b f) (only : Subsingleton (R →ₐ[k] k)) :
    D.GeometricAction (FiniteKernel.exponent k R) g b f where
  u := a.u.automorphism only
  v := a.v.automorphism only
  compat := a.compat
  cov := a.cov

end ThetaBaseChange.Sections
end
end ACSP.Inversion

namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)
variable (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
local notation "α" => Hamilton.action b ha hb d
open Inversion TensorProduct
variable {O : Subring (Matrix (I × J) (I × J) Rational)} {S : Choices B d} {c : ℕ}
    {k N Z X : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    [AddCommGroup X] {E : Evaluation k N Z} {T : TateLevels F I k Z X}
    {R U K U' K' U'' K'' J₀ : Type} [CommRing R] [Algebra k R] [Group U] [Group K]
    [Group U'] [Group K'] [Group U''] [Group K''] [Fintype J₀] [DecidableEq J₀] [Nonempty J₀]
    {C : ThetaExtension R U K} {C' : ThetaExtension (R ⊗[k] R) U' K'}
    {C'' : ThetaExtension (R ⊗[k] (R ⊗[k] R)) U'' K''}
    {Y : ThetaBaseChange C C' C''}
local notation "Δ" => domain O α

variable [FiniteDimensional k R]
local notation "c₀" => FiniteKernel.exponent k R

structure SchemeSections (A : OddTateTests S α O) (h : SmallLevel S α O c₀)
    (P : T.EvaluationPulls S E Δ) (Y : ThetaBaseChange C C' C'') (J₀ : Type)
    [Fintype J₀] [DecidableEq J₀] where
  basis : Basis J₀ k (T.level 1).space
  sections : Y.Sections J₀
  action : ∀ (g : Δ) (hg : (δ) g.val ∈ S.box.level),
    ∀ stable : ∀ z ∈ (T.level 1).space, P.action.classes g z ∈ (T.level 1).space,
      sections.SchemeAction Y.Δ (A.units h ⟨g.val,hg⟩) basis
        ((P.action.classes g).toLinearMap.restrict stable)
  cover : Cover k
  square : cover.Square
  pull : Pull square.seq E cover.onIdeal
    (P.action.middle ⟨inversion B d,inversion_domain ha hb b O⟩).toLinearMap
  mem : ∀ x, pull.classes x ∈ (T.level 1).space


variable [IsAlgClosed k] [CharP k 2]
def SchemeSections.order {A : OddTateTests S α O} {h : SmallLevel S α O c₀}
    {P : T.EvaluationPulls S E Δ}
    (G₀ : SchemeSections ha hb b A h P Y J₀) (only : Subsingleton (R →ₐ[k] k))
    (dimension : finrank k (T.level 1).space ^ 2 = finrank k R) :
    OrderSections ha hb b A h P Y J₀ where
  basis := G₀.basis
  sections := G₀.sections
  riemann_roch := dimension
  action g hg stable := (G₀.action g hg stable).geometric only
  cover := G₀.cover
  square := G₀.square
  pull := G₀.pull
  mem := G₀.mem

end
end ACSP.Arithmetic.HamiltonSplit
