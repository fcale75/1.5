import ACSP.HamiltonOrderPull
import ACSP.ThetaEndomorphisms
import ACSP.HamiltonSections
/-!
# Theta actions from the integral endomorphism ring

The congruence on sections is deduced from a single condition on
the endomorphism of A. Inversion belongs to the rational domain.
-/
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

structure OrderSections (A : OddTateTests S α O) (h : SmallLevel S α O c)
    (P : T.EvaluationPulls S E Δ) (Y : ThetaBaseChange C C' C'') (J₀ : Type)
    [Fintype J₀] [DecidableEq J₀] where
  basis : Basis J₀ k (T.level 1).space
  sections : Y.Sections J₀
  riemann_roch : finrank k (T.level 1).space ^ 2 = finrank k R
  action : ∀ (g : Δ) (hg : (δ) g.val ∈ S.box.level),
    ∀ stable : ∀ z ∈ (T.level 1).space, P.action.classes g z ∈ (T.level 1).space,
      sections.GeometricAction c (A.units h ⟨g.val,hg⟩) basis
        ((P.action.classes g).toLinearMap.restrict stable)
  cover : Cover k
  square : cover.Square
  pull : Pull square.seq E cover.onIdeal
    (P.action.middle ⟨inversion B d,inversion_domain ha hb b O⟩).toLinearMap
  mem : ∀ x, pull.classes x ∈ (T.level 1).space

def OrderSections.geometry {A : OddTateTests S α O} {h : SmallLevel S α O c}
    {P : T.EvaluationPulls S E Δ}
    (G₀ : OrderSections ha hb b A h P Y J₀) :
    Operators.SectionGeometry P.action S (T.level 1).space Y J₀ c where
  basis := G₀.basis
  sections := G₀.sections
  riemann_roch := G₀.riemann_roch
  action g hg stable := (G₀.action g hg stable).action (A.level h _)
  minus := inversion_domain ha hb b O
  cover := G₀.cover
  square := G₀.square
  pull := G₀.pull
  mem := G₀.mem

end
end ACSP.Arithmetic.HamiltonSplit
