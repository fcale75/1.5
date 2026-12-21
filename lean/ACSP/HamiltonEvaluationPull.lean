import ACSP.HamiltonScaledPull

/-! # Rational pullbacks from functoriality on the abelian variety -/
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

namespace SquareClass
variable (A : OddTateTests S (Hamilton.action b ha hb d) O) (C : SquareClass O P) (e : ℕ)
  (pol : C.polar C.L = (2^e : ℕ) • polarization b d)
local notation "den" => S.denominators Δ

variable {ev : O →+* AddMonoid.End X} (L : C.Functorial T E ev)
local notation "pull₀" => finite ha hb b A C e pol L


def evaluation : T.EvaluationPulls S E Δ where
  middle :=
    { cover := fun z => T.cover (E.π z)
      pull := fun g a h j => (T.middleAt E (a*j)).subtype.comp (((pull₀) g a h).middle j)
      maps := fun g a h j x => (((pull₀) g a h).middle j x).property
      transition := finite_one ha hb b A C e pol L
      comp := finite_mul ha hb b A C e pol L }
  rigid := fun g a h j c => ((pull₀) g a h).rigid j c

local notation "eval₀" => evaluation ha hb b A C e pol L

theorem forget (g : Δ) (a : OddIndex) (h : (den).valid g a) (j : OddIndex)
    (x : T.middleAt E j) :
    (eval₀).onLevel h j (T.forget E j x) = ((pull₀) g a h).classes j (T.forget E j x) :=
  Subtype.ext (((eval₀).finite_over h j x).symm.trans
    (congrArg Subtype.val (((pull₀) g a h).over j x)))

theorem onLevel (g : Δ) (a : OddIndex) (h : (den).valid g a) (j : OddIndex) :
    (eval₀).onLevel h j = ((pull₀) g a h).classes j := by
  apply LinearMap.ext
  intro z
  obtain ⟨n,hn⟩ := E.surj z.val
  let x : T.middleAt E j := ⟨n,show E.π n ∈ (T.level j).space from hn.symm ▸ z.property⟩
  have hx : T.forget E j x = z := Subtype.ext hn
  rw [← hx]
  exact forget ha hb b A C e pol L g a h j x

theorem geometry (D₀ : PointAction T S (Hamilton.action b ha hb d) O)
    (L₀ : C.Functorial T E D₀.ev)
    (g : Δ) (a : OddIndex) (h : (den).valid g a) (r : a.n • (α) g.val⁻¹ ∈ O) :
    Nonempty (D₀.Graph (evaluation ha hb b A C e pol L₀) g a h r) := by
  let H := finite ha hb b A C e pol L₀ g a h
  refine ⟨⟨H.graph,H.lifts,?_⟩⟩
  intro j u w he z
  rw [onLevel ha hb b A C e pol L₀ g a h j]
  exact H.compatible j u w he z

end SquareClass
end
end ACSP.Arithmetic.HamiltonSplit
