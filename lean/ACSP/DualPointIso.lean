import ACSP.OddTorsionQuotient

/-! # An injective map to the dual is bijective on geometric points -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
open HamiltonCurve Pole PrimeTate
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)

variable [Fintype J] [IsAlgClosed k]

variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

theorem same_torsion {n : ℕ} (odd : Odd n) :
    Nat.card (killedBy X n) = Nat.card (killedBy q.Dual n) := by
  have div : Function.Surjective (fun x : J → Points k => n • x) := by
    intro P
    choose Q h using fun i => divide_odd odd (P i)
    exact ⟨Q,funext h⟩
  have a : Finite q.φ.ker := by
    rw [q.ker]
    exact B.finite_subgroup.to_subtype
  have b : Finite q.dualMap.ker := by
    rw [dualMap,QuotientAddGroup.ker_mk']
    exact q.dual_finite.to_subtype
  exact (quotient_card q.φ q.onto a n div).trans
    (quotient_card q.dualMap q.dual_onto b n div).symm

theorem onto_dual (f : X →+ q.Dual) (inj : Function.Injective f) : Function.Surjective f := by
  intro y
  obtain ⟨P,rfl⟩ := q.dual_onto y
  obtain ⟨n,o,h⟩ := power_odd P
  let g : killedBy X n → killedBy q.Dual n := fun x => ⟨f x.val,by
    change n • f x.val = 0
    rw [← map_nsmul,show n • x.val = 0 from x.property,map_zero]⟩
  have pos : 0 < Nat.card (killedBy X n) := by
    have a : Finite q.φ.ker := by
      rw [q.ker]
      exact B.finite_subgroup.to_subtype
    have div : Function.Surjective (fun x : J → Points k => n • x) := by
      intro Q
      choose R h using fun i => divide_odd o (Q i)
      exact ⟨R,funext h⟩
    rw [quotient_card q.φ q.onto a n div]
    have : Finite (killedBy (J → Points k) n) := (B.finite n o).to_subtype
    exact Nat.card_pos
  have : Finite (killedBy X n) := (Nat.card_pos_iff.mp pos).2
  have : Finite (killedBy q.Dual n) :=
    (Nat.card_pos_iff.mp ((q.same_torsion o) ▸ pos : 0 < Nat.card (killedBy q.Dual n))).2
  have surj := ((Nat.bijective_iff_injective_and_card g).mpr
    ⟨fun x y e => Subtype.ext (inj (congrArg Subtype.val e)),q.same_torsion o⟩).2
  obtain ⟨x,e⟩ := surj ⟨q.dualMap P,show n • q.dualMap P = 0 by rw [← map_nsmul,h,map_zero]⟩
  exact ⟨x.val,congrArg Subtype.val e⟩

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
