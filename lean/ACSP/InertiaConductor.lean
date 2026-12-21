import ACSP.TameLogarithm

/-! # The codimension term and the positive ramification terms -/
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



variable {P : LocalOperators v} {e : K₂ ≃+* ℂ} {τ : Galois (v.adicCompletion F) →* GL (Fin 2) K₂}

structure LogMatch (P : LocalOperators v) (e : K₂ ≃+* ℂ)
    (τ : Galois (v.adicCompletion F) →* GL (Fin 2) K₂) where
  t : TameLog v
  c : GL (Fin 2) ℂ
  eqn : ∀ g : inertia (v.adicCompletion F),
    e.toRingHom.mapMatrix (τ g.val).val = transportWD c (P.withTame t g)

set_option maxHeartbeats 400000
variable (h : LogMatch P e τ)

theorem LogMatch.fixed (x : Fin 2 → K₂) (g : inertia (K)) :
    (τ g.val).val *ᵥ x = x ↔
    P.withTame h.t g *ᵥ columnChange e h.c x = columnChange e h.c x := by
  rw [← columnChange.action _ _ _ _ _ (h.eqn g), (columnChange e h.c).injective.eq_iff]

include h in
theorem LogMatch.tame :
    Module.finrank K₂ (fixedColumns τ (inertia (K))) =
      Module.finrank ℂ (P.columns (inertia (K)) True) := by
  apply columnChange.dim e h.c
  intro x
  rw [← P.invariants h.t]
  exact ⟨fun hx g => (h.fixed x g).mp (hx _ g.property),
    fun hx g hg => (h.fixed x ⟨g,hg⟩).mpr (hx _)⟩

include h in
theorem LogMatch.higher (S : Set (Galois (K))) (hw : S ⊆ wild (K)) :
    Module.finrank K₂ (fixedColumns τ S) =
      Module.finrank ℂ (P.columns S False) := by
  apply columnChange.dim e h.c
  intro x
  have f (g : inertia (K)) (m : g.val ∈ S) :
      (τ g.val).val *ᵥ x = x ↔
      (P.inertial g).val *ᵥ columnChange e h.c x = columnChange e h.c x := by
    rw [h.fixed x g,LocalOperators.withTame,h.t.wildZero _ (hw m),zero_smul,add_zero,
      Matrix.mul_one]
  exact ⟨fun hx => ⟨fun g m => (f g m).mp (hx _ m),False.elim⟩,
    fun hx g m => (f ⟨g,wild_inertia (hw m)⟩ m).mpr (hx.1 _ m)⟩

include h in
theorem LogMatch.wildKernel (g : Galois (K)) (m : g ∈ wild (K))
    (z : P.inertial ⟨g,wild_inertia m⟩ = 1) : τ g = 1 := by
  let i : inertia (K) := ⟨g,wild_inertia m⟩
  have zero : h.t.t i = 0 := h.t.wildZero i m
  have id : P.inertial i = 1 := z
  have one : P.withTame h.t i = 1 := by
    rw [LocalOperators.withTame,zero,zero_smul,add_zero,Matrix.mul_one,id,Units.val_one]
  apply Units.ext
  have eq : e.toRingHom.mapMatrix (τ g).val = (1 : M) :=
    (h.eqn i).trans (by rw [one,map_one])
  rw [← map_one e.toRingHom.mapMatrix] at eq
  exact Matrix.ext fun a b => e.injective (congrFun (congrFun eq a) b)

end
end ACSP.LocalGroups
