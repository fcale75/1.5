import ACSP.ReturnCurveEmbedding
import ACSP.DeckCharacterBound
import ACSP.DualPointIso

/-! # The dual accounts for every class trivialized by odd multiplication -/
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

open Inversion.Integrality Hermitian.QuaternionModel.Hamilton Matrix
open scoped Quaternion
variable [Fintype J] [IsAlgClosed k]

open AlgebraicGeometry CategoryTheory MonObj ProjectivePair.Cech
open ProjectivePair.Cech.PicardSystem ProjectivePair.Cech.LocalFrameMap
variable {A C : Type} [AddCommGroup A] [AddCommGroup C]
    {Z E : Over (Spec (CommRingCat.of k))} [GrpObj Z] [GrpObj E]
    [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    (v : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))
    (P : PicardSystem Z.left A)
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} (O : OriginClass u R)
set_option maxHeartbeats 1350000

attribute [local instance] PicardProducts.c PicardProducts.a
open OddCohomology
variable (back : J → (Z ⟶ E)) (T : PicardProducts E)
    (coord : ∀ j (x : X), v (.ofAdd x) ≫ back j = u (.ofAdd (q.isogeny.toPower x j)))

variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    (f : q.Dual →+ A) (inj : Function.Injective f)
    (compat : ∀ y, f (q.dualMap y) = curveSum P O back T y)
    (et : oddEtale Z)

include coord compat inj et in
theorem curve_torsion (j : OddIndex) (a : A) (ha : P.pullClass P (times Z j) a = 0) :
    a ∈ f.range := by
  have := SquareZero.comm_of_points v
  have fin : Finite (killedBy X j.n) := by
    have ker : Finite q.φ.ker := by
      rw [q.ker]
      exact B.finite_subgroup.to_subtype
    have div : Function.Surjective (fun y : J → Points k => j.n • y) := by
      intro y
      choose z h using fun i => HamiltonCurve.divide_odd j.odd (y i)
      exact ⟨z,funext h⟩
    suffices 0 < Nat.card (killedBy X j.n) from (Nat.card_pos_iff.mp this).2
    rw [quotient_card q.φ q.onto ker j.n div]
    have : Finite (killedBy (J → Points k) j.n) := (B.finite j.n j.odd).to_subtype
    exact Nat.card_pos
  have mem (x : killedBy q.Dual j.n) : f x.val ∈ P.killedClasses j := by
    have h : j.n • x.val = 0 := x.property
    obtain ⟨y,hy⟩ := q.dual_onto x.val
    rw [← hy,← map_nsmul] at h
    change P.pullClass P ((𝟙 Z)^j.n).left (f x.val) = 0
    rw [← hy,compat,q.curveSum_power v P O back T coord,← compat,h,map_zero]
  let g := fun x : killedBy q.Dual j.n => (⟨f x.val,mem x⟩ : P.killedClasses j)
  have sur := exhaust_by_characters (classCharacter v P j)
    (classCharacter_injective v P j et) g
    (fun x y e => Subtype.ext (inj (congrArg Subtype.val e))) (q.same_torsion j.odd)
  obtain ⟨x,h⟩ := sur ⟨a,ha⟩
  exact ⟨x.val,congrArg Subtype.val h⟩

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
