import ACSP.HamiltonSchemeSections
import ACSP.FactorInversion

/-! # Initial theta action with the inversion test on the complementary factor -/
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

structure FactorThetaSections (A : OddTateTests S α O) (h : SmallLevel S α O c₀)
    (P : T.EvaluationPulls S E Δ) (Y : ThetaBaseChange C C' C'') (J₀ : Type)
    [Fintype J₀] [DecidableEq J₀] where
  basis : Basis J₀ k (T.level 1).space
  sections : Y.Sections J₀
  action : ∀ (g : Δ) (hg : (δ) g.val ∈ S.box.level),
    ∀ stable : ∀ z ∈ (T.level 1).space, P.action.classes g z ∈ (T.level 1).space,
      sections.SchemeAction Y.Δ (A.units h ⟨g.val,hg⟩) basis
        ((P.action.classes g).toLinearMap.restrict stable)

set_option maxHeartbeats 1600000
namespace FactorThetaSections
variable {A : OddTateTests S (Hamilton.action b ha hb d) O} {h : SmallLevel S (Hamilton.action b ha hb d) O (FiniteKernel.exponent k R)}
    {P : T.EvaluationPulls S E (domain O (Hamilton.action b ha hb d))} (D₀ : FactorThetaSections ha hb b A h P Y J₀)
    {B₁ M W : Type} [AddCommGroup B₁] [AddCommGroup M] [Module k M]
    [AddCommGroup W] [Module k W] {E' : Evaluation k M W} {s : M →ₗ[k] M}
    {V : Cover k} {Q : V.Square} {r : P.action.Δ}
    {D₁ : LocalFunctions.FirstBundle k B₁} {inc : B₁ →+ X}
    {G : FactorRestriction (A := P.action) r Q E' s T D₁.Y}

def minus : P.action.Δ := ⟨inversion B d,inversion_domain ha hb b O⟩

omit [Nonempty J₀] in
include D₀ in
theorem with_factor (laws : G.InversionLaws (minus ha hb b (P := P)))
    (layers : ∀ j : OddIndex, j.n.Prime → Nonempty (BundleProducts D₁ G inc j))
    (free : ∃ u : D₁.Half, u.val 0 ≠ 0) :
    Nonempty (SchemeSections ha hb b A h P Y J₀) := by
  obtain ⟨layer⟩ := layers ⟨3,⟨1,rfl⟩⟩ (by change Nat.Prime 3; decide)
  obtain ⟨f,hf⟩ := FactorRestriction.split_inversion laws layer free
  exact ⟨⟨D₀.basis,D₀.sections,D₀.action,V,Q,f,hf⟩⟩

end FactorThetaSections
end
end ACSP.Arithmetic.HamiltonSplit
