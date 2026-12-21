import ACSP.IntegerLimit

/-! # The inverse limit is the adelic compact open subgroup, with its topology -/
namespace ACSP.Arithmetic.Principal
open Levels CategoryTheory ProfiniteGrp.ProfiniteCompletion
noncomputable section
variable {Γ T : Type} [Group Γ] [Fintype T] [DecidableEq T]
    (A : Γ →* Module.End ℤ (T → ℤ)) {m n : ℕ+}

theorem comparison {U : Type} [Group U] [TopologicalSpace U] [T2Space U]
    (c : Hat Γ →* U) (ct : Continuous c) (onto : Function.Surjective c)
    (eq : kernel A = c.ker) :
    ∃ e : inverseLimit A ≃ₜ* U, ∀ x, e (projection A x) = c x := by
  let p := projection A
  have pc : Continuous p := projection_continuous A
  have ps : Function.Surjective p := projection_surjective A
  have ker : p.ker = c.ker := (projection_kernel A).trans eq
  let f := p.liftOfSurjective ps ⟨c,ker.le⟩
  have fac (x : Hat Γ) : f (p x) = c x :=
    MonoidHom.liftOfRightInverse_comp_apply p _ (Function.rightInverse_surjInv ps) ⟨c,ker.le⟩ x
  have cf : Continuous f :=
    (pc.isClosedMap.isQuotientMap pc ps).continuous_iff.mpr
      (by rw [show f ∘ p = c from funext fac]; exact ct)
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro y
    obtain ⟨x,rfl⟩ := ps y
    rw [fac]
    exact fun h => MonoidHom.mem_ker.mp (ker.ge (MonoidHom.mem_ker.mpr h))
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨p x,fac x⟩
  have : CompactSpace (inverseLimit A) := ⟨by
    rw [← Set.range_eq_univ.mpr ps]
    exact isCompact_range pc⟩
  let e := MulEquiv.ofBijective f ⟨inj,sur⟩
  have ce : Continuous e.toEquiv := cf
  exact ⟨⟨e,cf,ce.homeoOfEquivCompactToT2.continuous_invFun⟩,fac⟩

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


theorem integer_completion (dense : DenseRange δ) :
    ∃ e : Principal.inverseLimit A ≃ₜ* (U).toSubgroup,
      ∀ x, e (Principal.projection A x) = c x := by
  have : CompactSpace (U).toSubgroup := isCompact_iff_compactSpace.mp cp
  exact Principal.comparison A c (congruence_continuous δ U cp)
    (hatMap_onto _ (dense_atLevel dense (U).isOpen)) (kernel_eq B I d)

theorem completion_on_lattice (dense : DenseRange δ) :
    ∃ e : Principal.inverseLimit A ≃ₜ* (U).toSubgroup,
      ∀ g : Γ, e (Principal.projection A (inclusion Γ g)) = atLevel δ (U).toSubgroup g := by
  obtain ⟨e,h⟩ := integer_completion B I d dense
  exact ⟨e,fun g => (h _).trans (congruence_apply δ U cp g)⟩

end
end ACSP.Arithmetic.IntegralRows
