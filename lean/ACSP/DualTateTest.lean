import ACSP.CurveTracePairing
import ACSP.CurveOddOrder

/-! # Testing integral homomorphisms into the dual by the Weil pairing -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X Y H V : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
    [Field k] [CharP k 2] [IsAlgClosed k] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup V] {B : TatePower F I k J}


/-- H is Hom(A,Aᵛ), V its rational coordinates. The maps 'test' evaluate
a point of Aᵛ against an integral Tate vector of A. Only joint separation
of points and factorization through multiplication by an odd prime enter. -/
structure DualMaps (F I k X Y H V : Type) [Field F] [NumberField F] [Field k]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup H] [AddCommGroup V] where
  matrix : H →+ V
  ev : H →+ (X →+ Y)
  test : ∀ (v : OddPlace F), (standardGroup (I := I) v) →+ (Y →+ Additive kˣ)
  detect : ∀ y, (∀ v z, test v z y = 0) → y = 0
  factor : ∀ (p : ℕ), p.Prime → Odd p → ∀ f, (∀ x, p • x = 0 → ev f x = 0) →
    ∃ g, f = p • g

namespace DualMaps
variable {q : TateQuotient B X} {D : DualMaps F I k X Y H V}
    {u : ∀ v : OddPlace F, (ringAt v)ˣ} {n : ℕ} {f : H}

/-- Tate pairing of a multiple nλ on the transported lattices. -/
structure OnLattices (D : DualMaps F I k X Y H V) (q : TateQuotient B X)
    (u : ∀ v : OddPlace F, (ringAt v)ˣ) (n : ℕ) (f : H) : Prop where
  at_place : ∀ (v : OddPlace F) (x : Vec I (FieldAt v)) (y : standardGroup v),
    D.test v y (D.ev f (q.component v x)) =
      Additive.ofMul (v.adjusted k 0 (u v) (.ofAdd (Sp.form y.val (n • x))))
  away : ∀ (v w : OddPlace F), v ≠ w → ∀ x y, D.test w y (D.ev f (q.component v x)) = 0

theorem OnLattices.kills (h : D.OnLattices q u n f) {p : ℕ} (odd : Odd p)
    (div : p ∣ n) (x : X) (hx : p • x = 0) :
    D.ev f x = 0 := by
  obtain ⟨s,z,hz,rfl⟩ := q.decompose p odd x hx
  apply D.detect
  intro w y
  rw [map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro v hv
  by_cases e : v = w
  · subst w
    have mem : n • z v ∈ standardGroup v := by
      obtain ⟨m,rfl⟩ := div
      rw [mul_comm,mul_smul]
      exact (standardGroup v).nsmul_mem (hz v hv) m
    rw [h.at_place,(v.adjusted_dual k 0 (u v)).integral _
      (integral_form v _ _ y.property mem)]
    rfl
  exact h.away _ _ e _ _

end DualMaps
end
end ACSP.Arithmetic.HamiltonSplit
