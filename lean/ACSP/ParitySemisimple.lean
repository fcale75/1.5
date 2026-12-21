import ACSP.ParityGood
import ACSP.JointTranslations
import ACSP.ClassicalAtSplit

/-! # Semisimplicity at the level enlarged by scalar ideles -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) {R : ReductionAtTwo B r}
    (M : (Galois F →* GL (Fin 2) (Coeff 2)) → Prop)

variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)

variable (hr : r ∈ E) (un : regularOff J d Y E)

variable (hd : B.definite) (norm : B.NormTheorem)
    (reg : ∀ q : A, regularAt B q.val) (m : A → ℕ)
    (lev : ∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q))



include hd norm in
theorem finite_classes (w : Pl) : Finite (Classes J.points.diagonal.range
    (withScalars J.points.scalar Y.level.toSubgroup)) := by
  let V : OpenSubgroup L.H := ⟨withScalars J.points.scalar Y.level.toSubgroup,
    Subgroup.isOpen_mono (show Y.level.toSubgroup ≤ _ from le_sup_right) Y.level.isOpen⟩
  exact J.points.finite_at_level J.compact_normOne hd norm V w

include hd norm in
theorem semisimple {K : Type} [Field K] [CharZero K] (q : away S E) :
    End.IsSemisimple (hecke K J.points.diagonal.range
      (withScalars J.points.scalar Y.level.toSubgroup) (reps J d S Y hr un q)) := by
  have := J.points.finite_at_level J.compact_normOne hd norm Y.level r
  let p := primeAt J d S Y hr un q
  exact semisimple_at_larger_level (U := Y.level.toSubgroup) le_sup_right
    (LocalGroups.Norms.operator Y.level_compact p).representatives
    (representatives J d S Y hr un q) (LocalGroups.Norms.semisimple Y.level_compact
      (squareFactors_range B J.points.diagonal) p)

theorem commute_hecke {K : Type} [Field K] :
    Pairwise (fun q p : away S E => Commute
      (hecke K J.points.diagonal.range (withScalars J.points.scalar Y.level.toSubgroup)
        (reps J d S Y hr un q))
      (hecke K J.points.diagonal.range (withScalars J.points.scalar Y.level.toSubgroup)
        (reps J d S Y hr un p))) := by
  intro q p ne
  apply LinearMap.ext
  intro f
  funext c
  have hq := representatives J d S Y hr un q
  have hp := representatives J d S Y hr un p
  rw [End.mul_apply,End.mul_apply,← DoubleCoset.out_eq' c,hecke_apply hq,hecke_apply hp]
  simp only [hecke_apply hp,hecke_apply hq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨x,rfl⟩ := rep_support J d S Y hr un p hb
  obtain ⟨y,rfl⟩ := rep_support J d S Y hr un q ha
  have diff : q.val.val ≠ p.val.val := fun e => ne (Subtype.ext (Subtype.ext e))
  rw [mul_assoc,mul_assoc,((L.factor q.val.val).apart y _ (L.disjoint diff x)).eq]

theorem frobenius_dense (big : S ∈ cofinite) (fin : E.Finite) (q : away S E) :
    Dense {g | ∃ p : away S E, p ≠ q ∧ IsConj g (C.frob p.val.val)} := by
  apply (C.toFrobeniusPlaces.dense (inter_mem big (fin.insert q.val.val).compl_mem_cofinite)).mono
  rintro g ⟨v,⟨hv,h⟩,hg⟩
  refine ⟨⟨⟨v,hv⟩,fun e => h (Or.inr e)⟩,fun eq => h (Or.inl ?_),hg⟩
  exact congrArg (fun w : away S E => w.val.val) eq

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

