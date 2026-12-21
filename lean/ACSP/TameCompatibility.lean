import ACSP.ArtinParameter

/-! # One tame logarithm in the construction of the parameter -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke
open Hermitian Hermitian.QuaternionModel Weil Picard OddDivision LocalInertia
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2

open scoped Matrix
open QuadraticForms
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "G" => GL (Fin 2) ℂ
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ



variable (P : LocalOperators v) (e : K₂ ≃+* ℂ) (ρ : Galois F →* GL (Fin 2) K₂)

def LocalOperators.fromTameLog : Prop :=
  (∃ t : TameLog v, ∀ g,
    e.toRingHom.mapMatrix (((arithmeticPrimes F).onInertia v ρ) g).val *
      (1 - t.t g • P.monodromy) = (P.inertial g).val) ∧
  ∃ B : M, IsNilpotent (B - 1) ∧ Commute P.frobenius.val B ∧
    e.toRingHom.mapMatrix (ρ ((arithmeticPrimes F).decomposition v P.lift)).val =
      P.frobenius.val * B

def LocalOperators.tameCompatible : Prop :=
  ∃ W : LocalOperators v, W.lift = P.lift ∧ W.fromTameLog e ρ ∧ P.halfTwist W

variable {P e ρ}

theorem LocalOperators.tameCompatible.compatible (h : P.tameCompatible e ρ) :
    P.compatible e ρ := by
  obtain ⟨W,lift,⟨⟨t,i⟩,f⟩,tw⟩ := h
  exact ⟨W,lift,⟨⟨t.t,i⟩,f⟩,tw⟩

set_option maxHeartbeats 1600000
theorem LocalOperators.tameCompatible.conductor (h : P.tameCompatible e ρ)
    {a : ℕ} (ha : P.artin a) : ArtinAt v ρ a := by
  obtain ⟨W,_,⟨⟨t,i⟩,_⟩,c,act,mon,_⟩ := h
  refine LogMatch.artin (e := e) ⟨t,c,?_⟩ ha
  intro g
  change e.toRingHom.mapMatrix (((arithmeticPrimes F).onInertia v ρ) g).val =
    c.val * ((P.inertial g).val * (1 + t.t g • P.monodromy)) * (c⁻¹).val
  apply transportWD.inertia _ _ _ _ _ P.square
  rw [← mon,i,act]

end
end ACSP.LocalGroups
