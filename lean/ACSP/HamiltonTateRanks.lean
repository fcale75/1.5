import ACSP.TateWeights
import ACSP.OddTranslations

/-!
# Determining the space of invariants by dimension

At level j, translate the fixed space by a/j, with a running over
residues in all the symplectic coordinates. Distinct residues have
distinct weights. Their total dimension is at most the dimension of
the level, and the first level already attains the bound.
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

local notation "Λ" => fun v : OddPlace F => Sp.Parameter.lattice (I := I) (ringAt v)
open scoped Classical

structure TateLevels.Ranks (T : TateLevels F I k Z X) : Prop where
  finiteDim : ∀ j, FiniteDimensional k (T.level j).space
  upper : ∀ j, finrank k (T.level j).space ≤
    j.n^(2 * (finrank ℚ F * Fintype.card I)) * finrank k (T.level 1).space

theorem Operators.distinct_weights (H : Operators A S i) (j : OddIndex)
    (s : Finset (OddPlace F)) (hs : ∀ v : OddPlace F, (j.n : 𝓞 F) ∈ v.val.asIdeal → v ∈ s) :
    Function.Injective (fun x : Vec I (Residues.RingAt F j) =>
      H.weights s (Residues.vector j x)) := by
  intro x y h
  funext a
  apply Residues.recover
  intro v hv
  have diff : Residues.vector j x v - Residues.vector j y v ∈ (Λ) v := by
    apply (H.conductor v).separates
    funext l
    simpa only [Operators.weights,hs v hv,↓reduceIte] using congrFun h ⟨v,l⟩
  exact diff a

namespace TateAction
variable [CharP k 2] [IsAlgClosed k] {T : TateLevels F I k Z X}
    (G : TateAction T A S i) (R : T.Ranks)

theorem stable (j : OddIndex) (v : OddPlace F) (m : Vec I (FieldAt v))
    (hm : m ∈ j.domain (ringAt v)) (z : Z) (hz : z ∈ (T.level j).space) :
    G.isogenies.operators.u v m z ∈ (T.level j).space := by
  have e := T.tower.translation_eq (i := v) (j := j) m hm ⟨z,hz⟩
  exact e.symm ▸ (T.tower.term j m hm ⟨z,hz⟩).property

theorem first_fixed : (T.level 1).space ≤ G.isogenies.operators.initial := by
  intro z hz v m hm
  have h := (OddIndex.mem_one (ringAt v) m).mpr hm
  have e := T.tower.translation_eq (i := v) (j := 1) m h ⟨z,hz⟩
  refine e.trans ?_
  change ((T.level 1).op (T.point 1 v ⟨m,h⟩).toMul ⟨z,hz⟩).val = z
  rw [TateLevels.point,OddTorsion.point_one]
  exact congrArg Subtype.val ((T.level 1).identity ⟨z,hz⟩)

set_option maxHeartbeats 800000 in
include R in
theorem at_level (j : OddIndex) :
    (T.level 1).space = G.isogenies.operators.initial ⊓ (T.level j).space := by
  let H := G.isogenies.operators
  let V := (T.level j).space
  let U := H.initial ⊓ V
  have : FiniteDimensional k V := R.finiteDim j
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le (show U ≤ V from inf_le_right)
  let M := Vec I (Residues.RingAt F j)
  let d₀ := 2 * (finrank ℚ F * Fintype.card I)
  have card : Nat.card M = j.n^d₀ := Residues.vector_size j
  have : Finite M := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero _ j.nz))
  let _ := Fintype.ofFinite M
  obtain ⟨s,hs⟩ := Residues.finite_places j F
  let r : M → ∀ v : OddPlace F, Vec I (FieldAt v) := Residues.vector j
  let w := fun x => H.weights s (r x)
  have sep : Function.Injective w := H.distinct_weights j s hs
  choose b maps eigen using fun x => H.translates s (r x) V
    (fun v => G.stable j v _ (Residues.domain j x v))
  have bound := Theta.multiplicity (show U ≤ V from inf_le_right)
    H.integralOp H.integral_commute w sep b (fun x z h => maps x z h.2)
    (fun x z h => eigen x z h.1)
  rw [← Nat.card_eq_fintype_card,card] at bound
  have incl : (T.level 1).space ≤ V :=
    T.tower.incl (show (1 : OddIndex) ≤ j from ⟨j,(mul_one j).symm⟩)
  exact Submodule.eq_of_le_of_finrank_le (show (T.level 1).space ≤ U from
    le_inf G.first_fixed incl) (Nat.le_of_mul_le_mul_left (bound.trans (R.upper j))
      (pow_pos (Nat.pos_of_ne_zero j.nz) _))

include R in
theorem initial_eq : G.isogenies.operators.initial = (T.level 1).space := by
  refine le_antisymm ?_ G.first_fixed
  intro z hz
  obtain ⟨j,hj⟩ := T.cover z
  rw [G.at_level R j]
  exact ⟨hz,hj⟩

end TateAction
end HamiltonSplit
end
end ACSP.Arithmetic
