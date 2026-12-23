import ACSP.ArtinParameter

/-! # A tame two-dimensional Weil–Deligne parameter has conductor at most two -/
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



attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra

theorem LocalOperators.artin.tame_bound {P : LocalOperators v} {a : ℕ} (h : P.artin a)
    (tame : ∀ w : wild (K), P.inertial (Subgroup.inclusion wild_inertia w) = 1) :
    a ≤ 2 := by
  obtain ⟨s,E,u,m,_,_,_,_,_,_,_,_,pos,sum,eq⟩ := h
  have vanish : restrictions E (inertia (K)) * s = 0 := by
    rw [sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have full : P.columns (lowerWild E u i) False = ⊤ := by
      refine eq_top_iff.mpr fun x _ => ⟨fun g hg => ?_,fun nope => nope.elim⟩
      have trivial : P.inertial g = 1 := tame ⟨g.val,hg.1⟩
      rw [trivial,Units.val_one,one_mulVec]
    rw [full,finrank_top]
    simp
  have zero := (mul_eq_zero.mp vanish).resolve_left pos.ne'
  omega

end
end ACSP.LocalGroups
