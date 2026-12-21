import ACSP.HamiltonTateLevels
import ACSP.HamiltonDescent

/-!
# The finite Weil pairing gives the commutator in Tate coordinates

The input formula is evaluated on lifts of two points of A[j²],
before dividing the translation parameters by j.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d

open Inversion Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D]
local notation "ρ" => FiniteIsometries.diagonal B d

variable {X : Type} [AddCommGroup X]
variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}

attribute [local instance] OddPlace.prime_fact
variable [CharP k 2] [IsAlgClosed k]

structure FinitePairing (T : TateLevels F I k Z X) (S : Choices B d) where
  exponent : ℕ
  unit : ∀ v : OddPlace F, (ringAt v)ˣ
  normalized : S.scale = OddPlace.idele F
  weil : ∀ (j : OddIndex) (v : OddPlace F) x y m n,
    (T.torsion j).label x = T.q v m → (T.torsion j).label y = T.q v n →
    (T.level j).Pairing x.toMul y.toMul
      (v.adjusted k exponent (unit v) (.ofAdd ((j.n : FieldAt v)^2 * Sp.form n m)))

structure TateData (T : TateLevels F I k Z X) (A : Inversion.Action E (B.hermitian d).group)
    (S : Choices B d) (i : I) extends FinitePairing T S where
  point : B.pointAt d i ∈ A.Δ
  domain : ∀ g, (∀ w : Pl, ∀ h : (2 : 𝓞 F) ∈ w.asIdeal,
    (ρ) g w ∈ S.two w h) → g ∈ A.Δ
  pullback : ∀ (g : A.Δ) (a : OddIndex), S.Clears ((ρ) g.val)⁻¹ a →
    Nonempty (T.Isogeny S ((ρ) g.val) a (A.classes g).toLinearMap)

/-- Local Tate data supplemented by the orthogonality between places.
This last property follows from approximation in TateOrthogonal. -/
structure TateAction (T : TateLevels F I k Z X) (A : Inversion.Action E (B.hermitian d).group)
    (S : Choices B d) (i : I) extends TateData T A S i where
  orthogonal : ∀ (j : OddIndex) (w v : OddPlace F), w ≠ v → ∀ x y m n,
    (T.torsion j).label x = T.q w m → (T.torsion j).label y = T.q v n →
    (T.level j).Pairing x.toMul y.toMul 1

namespace TateAction
variable {T : TateLevels F I k Z X} (G : TateAction T A S i)

include G in
theorem commutator (v : OddPlace F) :
    T.tower.Pairing v (fun x y => rationalCharacter v.p (v.nonzero k)
      (v.localTrace (2^G.exponent * (S.scale v.val).val * ((G.unit v).val.val * Sp.form y x)))) := by
  intro j x y
  have h := G.weil j v _ _ _ _
    ((T.torsion j).label_point (T.q v) (T.van v) x)
    ((T.torsion j).label_point (T.q v) (T.van v) y)
  rw [OddIndex.pairing,OddPlace.adjusted_apply,← G.normalized] at h
  exact h

def isogenies : Isogenies A S i OddIndex where
  point := G.point
  domain := G.domain
  tower := T.tower
  exponent := G.exponent
  unit := G.unit
  normalized := G.normalized
  commutator := G.commutator
  apart v w h j x y := G.orthogonal j w v h _ _ _ _
    ((T.torsion j).label_point (T.q w) (T.van w) x)
    ((T.torsion j).label_point (T.q v) (T.van v) y)
  pull v g := by
    obtain ⟨a,ha,hb⟩ := S.clear_both ((ρ) g.val)
    obtain ⟨H⟩ := G.pullback g a hb
    exact H.pulls ha v

end TateAction
end HamiltonSplit
end
end ACSP.Arithmetic


