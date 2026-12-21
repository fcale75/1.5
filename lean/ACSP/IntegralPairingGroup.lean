import ACSP.IntegralStabilizerAll

/-! # Integral isometries in the actual basis used for reduction -/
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


local notation "P" => ShortCover.isometries (pairing B d (embed B I))

theorem group_comparison :
    ∃ e : P ≃* Γ, ∀ (g : P) (x : T → ℤ), A (e g) x = g.val x := by
  choose t ht using axes B I
  let a := lift B d u t ht
  have eq : Γ = a.range := standard_lattice_all B I d t ht
  let b := a.codRestrict Γ (fun g => by rw [eq]; exact ⟨g,rfl⟩)
  have act (g : P) (x : T → ℤ) : A (b g) x = g.val x := by
    apply faithful B I
    change u (operator B I d (b g) x) = _
    rw [operator_apply]
    exact lift_apply B d u t ht g x
  have inj : Function.Injective b := by
    intro g h e
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    rw [← act,← act,e]
  have sur : Function.Surjective b := by
    intro g
    have h : g.val ∈ a.range := eq ▸ g.property
    obtain ⟨q,hq⟩ := h
    exact ⟨q,Subtype.ext hq⟩
  exact ⟨MulEquiv.ofBijective b ⟨inj,sur⟩,act⟩

end
end ACSP.Arithmetic.IntegralRows
