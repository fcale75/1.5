import ACSP.CurveResidues

/-! # Counting the image of odd division points by global residues -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter Inversion Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
open HamiltonCurve
open scoped Classical
variable {k : Type} [Field k]

namespace TorsionBound
variable (H : TorsionBound k)
include H


theorem finite_power (A : Type) [Finite A] (j : OddIndex) :
    {x : A → Points k | j.n • x = 0}.Finite := by
  have := H.finite j
  let g : {x : A → Points k // j.n • x = 0} → (A → {P : Points k // j.n • P = 0}) :=
    fun x i => ⟨x.val i,congrFun x.property i⟩
  apply Set.finite_coe_iff.mp
  exact Finite.of_injective g (fun x y h => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun h i)))

theorem onto_of_standard (b : Basis J ℚ F)
    (q : OddVectors F I →+ (I × J → Points k))
    (ker : ∀ y, q y = 0 ↔ y ∈ allIntegral F I)
    (j : OddIndex) (x : I × J → Points k) (hx : j.n • x = 0) : x ∈ q.range := by
  have := H.finite j
  let f : Vec I (Residues.RingAt F j) → (I × J → {P : Points k // j.n • P = 0}) :=
    fun y i => ⟨q (Residues.fractions j y) i,by
      have e := (ker _).mpr (Residues.killed j y)
      rw [map_nsmul] at e
      exact congrFun e i⟩
  have inj : Function.Injective f := by
    intro y z h
    apply Residues.distinguish
    apply (ker _).mp
    rw [map_sub,sub_eq_zero]
    exact funext fun i => congrArg Subtype.val (congrFun h i)
  have onto : Function.Surjective f := by
    refine ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,
      le_antisymm (Nat.card_le_card_of_injective f inj) ?_⟩).2
    rw [Nat.card_fun,Residues.vector_size,Nat.card_eq_fintype_card (α := I × J),Fintype.card_prod,
      finrank_eq_card_basis b,mul_comm (Fintype.card J),pow_mul j.n 2]
    exact Nat.pow_le_pow_left (H.upper j) _
  obtain ⟨y,hy⟩ := onto (fun i => ⟨x i,congrFun hx i⟩)
  exact ⟨Residues.fractions j y,funext fun i => congrArg Subtype.val (congrFun hy i)⟩

end TorsionBound


end
end ACSP.Arithmetic.HamiltonSplit

