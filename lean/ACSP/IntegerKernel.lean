import ACSP.IntegerLevelSeparation

/-! # Equality of the two congruence kernels inside the profinite completion -/
namespace ACSP.Arithmetic.Principal
open Levels ProfiniteGrp.ProfiniteCompletion
noncomputable section
variable {Γ T : Type} [Group Γ] [Fintype T] [DecidableEq T]
    (A : Γ →* Module.End ℤ (T → ℤ)) (n : ℕ+)

set_option backward.isDefEq.respectTransparency false in
theorem coordinate_clopen :
    IsClopen {x : Hat Γ | x.val (subgroup A n) = 1} := by
  let Q := (diagram (GrpCat.of Γ)).obj (subgroup A n)
  have : DiscreteTopology Q := ⟨rfl⟩
  have c : Continuous (fun x : Hat Γ => (x.val (subgroup A n) : Q)) :=
    (continuous_apply _).comp continuous_subtype_val
  exact (isClopen_discrete ({1} : Set Q)).preimage c

theorem dense_iff {X Y : Type} [TopologicalSpace Y] {j : X → Y}
    (d : DenseRange j) {P Q : Set Y} (p : IsClopen P) (q : IsClopen Q)
    (eq : ∀ x, j x ∈ P ↔ j x ∈ Q) (y : Y) : y ∈ P ↔ y ∈ Q := by
  apply d.induction_on (p := fun z => z ∈ P ↔ z ∈ Q) y _ eq
  have e : {z | z ∈ P ↔ z ∈ Q} = (P ∩ Q) ∪ (Pᶜ ∩ Qᶜ) := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff]
    tauto
  rw [e]
  exact (p.1.inter q.1).union (p.compl.1.inter q.compl.1)

end
end ACSP.Arithmetic.Principal

namespace ACSP.Arithmetic.IntegralRows
open Topology Filter Hermitian Hermitian.QuaternionModel Module NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (I : Type)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "R" => RingOfIntegers.basis F
local notation "J" => Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "T" => (I × Fin 4 × J)
variable [Fintype I] [DecidableEq I] (d : I → Fˣ)
local notation "H" => B.hermitian d
local notation "u" => embed B I
local notation "δ" => FiniteIsometries.diagonal B d
local notation "M" => FiniteIsometries.factors B d

local notation "U" => (LocalGroups.Box.level (standardBox B I d))
local notation "Γ" => lattice (FiniteIsometries.diagonal B d) (LocalGroups.Box.level (standardBox B I d))
open scoped Classical

open Levels
local notation "cp" => LocalGroups.Box.level_compact (standardBox B I d)
local notation "A" => representation B I d
local notation "c" => congruence (FiniteIsometries.diagonal B d)
  (LocalGroups.Box.level (standardBox B I d)) (LocalGroups.Box.level_compact (standardBox B I d))

variable [CharZero D]

set_option maxHeartbeats 1200000 in
theorem reduction_iff (n : ℕ+) (x : Hat Γ) :
    x.val (Principal.subgroup A n) = 1 ↔ c x ∈ testSet B I d n := by
  apply Principal.dense_iff (inclusion_dense Γ) (Principal.coordinate_clopen A n)
    ((testSet_clopen B I d n).preimage (congruence_continuous δ U cp)) _ x
  intro g
  change (QuotientGroup.mk g : Γ ⧸ (Principal.subgroup A n).toSubgroup) = 1 ↔
    c (inclusion Γ g) ∈ testSet B I d n
  rw [QuotientGroup.eq_one_iff,Principal.test,congruence_apply,testSet,Set.mem_iInter]
  exact forall_congr' fun j => (column_rational B I d n (Pi.single j 1) g).symm

theorem kernel_eq : Principal.kernel A = (c).ker := by
  apply Subgroup.ext
  intro x
  change (∀ n, x.val (Principal.subgroup A n) = 1) ↔ c x = 1
  rw [← tests_separate]
  exact forall_congr' fun n => reduction_iff B I d n x

end
end ACSP.Arithmetic.IntegralRows
