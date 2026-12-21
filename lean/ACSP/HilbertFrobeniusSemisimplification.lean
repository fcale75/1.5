import ACSP.WeilDeligneTransport

/-! # Local compatibility in the normalization of BLGGT, Theorem 2.1.1(2)

Take a geometric lift, and choose the extension of the tame character
vanishing at this lift. Write the associated Weil–Deligne operators in
the Galois basis after extending scalars. Frobenius semisimplification
removes the commuting unipotent part. -/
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

/-- The restrictions of WD(ρ)^{F-ss} needed in the argument. -/
def LocalOperators.fromGalois : Prop :=
  (∃ t : inertia (K) → ℂ, ∀ g,
    e.toRingHom.mapMatrix (((arithmeticPrimes F).onInertia v ρ) g).val *
      (1 - t g • P.monodromy) = (P.inertial g).val) ∧
  ∃ B : M, IsNilpotent (B - 1) ∧ Commute P.frobenius.val B ∧
    e.toRingHom.mapMatrix (ρ ((arithmeticPrimes F).decomposition v P.lift)).val =
      P.frobenius.val * B

/-- Isomorphism with the twist by |det|^(-1/2). The twist is trivial on
inertia and on the monodromy operator. -/
def LocalOperators.halfTwist (W : LocalOperators v) : Prop :=
  ∃ c : G, (∀ g, (W.inertial g).val = transportWD c (P.inertial g).val) ∧
    W.monodromy = transportWD c P.monodromy ∧
    ∀ s : ℂˣ, s.val = (Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ) →
    ∀ ϖ : (K)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) →
      W.frobenius.val = transportWD c (((complexHalf v s ϖ)⁻¹).val • P.frobenius.val)

def LocalOperators.compatible : Prop :=
  ∃ W : LocalOperators v, W.lift = P.lift ∧ W.fromGalois e ρ ∧ P.halfTwist W

variable {P e ρ}

theorem LocalOperators.compatible.matches (h : P.compatible e ρ) :
    P.matchesGalois e ρ := by
  obtain ⟨W,lift,⟨⟨t,i⟩,B,nil,comm,f⟩,c,act,mon,fr⟩ := h
  refine ⟨c,t,fun g => ?_,fun _ => ?_⟩
  · apply transportWD.inertia _ _ _ _ _ P.square
    rw [← mon,i,act]
  obtain ⟨s,pos,_⟩ := positive_half v
  obtain ⟨ϖ,hϖ⟩ := Standard.exists_uniformizer v
  specialize fr s pos ϖ hϖ
  have ht : (complexHalf v s ϖ)⁻¹ = s := by simp [complexHalf,hϖ]
  rw [ht,pos] at fr
  rw [fr] at comm
  rw [lift,fr] at f
  exact transportWD.frobenius c _ _ B _ (pos ▸ s.ne_zero) nil comm f

end
end ACSP.LocalGroups
