import ACSP.TraceUnit
import ACSP.HamiltonOperators
import ACSP.OddTowerLaw

/-!
# Obtaining the odd translation operators from finite theta groups

The parameter order is (character, translation). Thus the pairing
in the Schrödinger multiplication law on m,n is Sp.form n m.
Only finite commutators and compatibility of pullback are needed.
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

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}

attribute [local instance] OddPlace.prime_fact
variable [CharP k 2] [IsAlgClosed k] {J : Type} [Preorder J] [IsDirectedOrder J]

structure Isogenies (A : Inversion.Action E (B.hermitian d).group) (S : Choices B d)
    (i : I) (J : Type) [Preorder J] where
  point : B.pointAt d i ∈ A.Δ
  domain : ∀ g, (∀ w : Pl, ∀ h : (2 : 𝓞 F) ∈ w.asIdeal,
    (ρ) g w ∈ S.two w h) → g ∈ A.Δ
  tower : OddTower k Z J (fun v : OddPlace F => Vec I (FieldAt v))
  exponent : ℕ
  unit : ∀ v : OddPlace F, (ringAt v)ˣ
  normalized : S.scale = OddPlace.idele F
  commutator : ∀ v, tower.Pairing v (fun x y =>
    rationalCharacter v.p (v.nonzero k) (v.localTrace
      (2^exponent * (S.scale v.val).val * ((unit v).val.val * Sp.form y x))))
  apart : ∀ v w, w ≠ v → ∀ j (x : tower.domain j w) (y : tower.domain j v),
    (tower.level j).Pairing (tower.point j w x).toMul (tower.point j v y).toMul 1
  pull : ∀ v (g : A.Δ), tower.Pulls v (A.classes g).toLinearMap
    (act ((S.place v).factor.proj ((ρ) g.val)))

namespace Isogenies
variable (G : Isogenies A S i J)

omit [IsDirectedOrder J] in
theorem phase_square (v : OddPlace F) (x y : Vec I (FieldAt v)) :
    (phase (v.adjusted k G.exponent (G.unit v)) x y)^2 =
      rationalCharacter v.p (v.nonzero k)
        (v.localTrace (2^G.exponent * (S.scale v.val).val * ((G.unit v).val.val * Sp.form y x))) := by
  rw [phase, sq, ← map_mul, ← ofAdd_add, add_halves, v.adjusted_apply, G.normalized]

def operators : Operators A S i where
  point := G.point
  domain := G.domain
  ψ v := v.adjusted k G.exponent (G.unit v)
  conductor v := v.adjusted_dual k G.exponent (G.unit v)
  u := G.tower.translation
  law v := G.tower.law v _ (by
    intro j x y
    dsimp only
    rw [G.phase_square]
    exact G.commutator v j x y)
  commute v w h n m z := G.tower.commute w v (G.apart v w h) m n z
  cov v g m z := G.tower.covariance (G.pull v g) m z

end Isogenies
end HamiltonSplit
end
end ACSP.Arithmetic

