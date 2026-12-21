import ACSP.HamiltonSquareClass

/-! # Functoriality on rigidified powers under actual endomorphisms -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion Inversion.Integrality Matrix
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
    {O : Subring (Matrix (I × J) (I × J) Rational)} {P : Type} [AddCommGroup P]
local notation "Mat" => Matrix (I × J) (I × J) Rational
variable (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
local notation "α" => Hamilton.action b ha hb d
local notation "Δ" => domain O α

variable {k N Z X : Type} [Field k] [AddCommGroup N] [Module k N]
    [AddCommGroup Z] [Module k Z] [AddCommGroup X]
    {T : TateLevels F I k Z X} {E : Evaluation k N Z}
    {S : Choices B d} {C : SquareClass O P}


abbrev TateLevels.middleAt (T : TateLevels F I k Z X) (E : Evaluation k N Z) (j : OddIndex) :=
  (T.level j).space.comap E.π

def TateLevels.forget (T : TateLevels F I k Z X) (E : Evaluation k N Z) (j : OddIndex) :
    T.middleAt E j →ₗ[k] (T.level j).space :=
  (E.π.comp (T.middleAt E j).subtype).codRestrict _ (fun x => x.property)

/-- An endomorphism u and an identification u* M = M^(a²) give
pullbacks on the evaluation sequence. The last three fields express
naturality for lifts of translations over u. -/
structure IntegralPullback (T : TateLevels F I k Z X) (E : Evaluation k N Z)
    (u : AddMonoid.End X) (a : OddIndex) where
  middle : ∀ j, T.middleAt E j →ₗ[k] T.middleAt E (a*j)
  classes : ∀ j, (T.level j).space →ₗ[k] (T.level (a*j)).space
  over : ∀ j z, T.forget E (a*j) (middle j z) = classes j (T.forget E j z)
  rigid : ∀ j c, (middle j ⟨E.ι c,by
    change E.π (E.ι c) ∈ (T.level j).space
    rw [E.kill]
    exact Submodule.zero_mem _⟩).val = E.ι c
  graph : ∀ j, ThetaExtension.Symmetry.Pullback (T.level j).S (T.level (a*j)).S
  lifts : ∀ j x y, u ((T.torsion (a*j)).label y) = (T.torsion j).label x →
    (graph j).Over x.toMul y.toMul
  compatible : ∀ j g h, (g,h) ∈ (graph j).graph → ∀ z : (T.level j).space,
    classes j ((T.level j).ρ g z) = (T.level (a*j)).ρ h (classes j z)

/-- The data here are indexed by endomorphisms of the variety,
independently of the isometry group and choices of denominators. -/
structure SquareClass.Functorial (C : SquareClass O P)
    (T : TateLevels F I k Z X) (E : Evaluation k N Z)
    (ev : O →+* AddMonoid.End X) where
  pull : ∀ (u : O) (a : OddIndex), C.scales u a → IntegralPullback T E (ev u) a
  transition : ∀ (a : OddIndex) (s : C.scales (a.n • (1 : O)) a) j x,
    ((pull _ a s).middle j x).val = x.val
  comp : ∀ (u v : O) (a b : OddIndex) hu hv huv j x,
    ((pull (v*u) (a*b) huv).middle j x).val =
      ((pull u a hu).middle (b*j) ((pull v b hv).middle j x)).val

end
end ACSP.Arithmetic.HamiltonSplit
