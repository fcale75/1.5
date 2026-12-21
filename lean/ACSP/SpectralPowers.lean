import ACSP.SpectralMaximal
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Powers of a spectral operator over an algebraic extension of a finite field

The operator may have nilpotent part. Its positive powers need only
repeat, and no single finite field of definition is required. -/
namespace ACSP.Picard
noncomputable section
variable (F : Type) [Field F] [Finite F] {k V : Type} [Field k]
    [Algebra F k] [Algebra.IsAlgebraic F k] [AddCommGroup V] [Module k V]

include F in
theorem repeat_powers [FiniteDimensional k V] (u : Module.End k V) :
    ∃ m n : ℕ, 0 < n ∧ u ^ (m+n) = u ^ m := by
  let : Module F V := Module.compHom V (algebraMap F k)
  have : IsScalarTower F k V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : SMulCommClass k F V := ⟨fun a b v => smul_comm a (algebraMap F k b) v⟩
  have h : IsIntegral F u := isIntegral_trans (A := k) u (Algebra.IsIntegral.isIntegral u)
  let R := Algebra.adjoin F ({u} : Set (Module.End k V))
  have : Module.Finite F R := Algebra.finite_adjoin_simple_of_isIntegral h
  have : Finite R := Module.finite_of_finite F
  let v : R := ⟨u,Algebra.subset_adjoin (Set.mem_singleton u)⟩
  obtain ⟨a,b,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => v^n)
  have aux (a b : ℕ) (lt : a < b) (e : v^a = v^b) :
      ∃ m n : ℕ, 0 < n ∧ u ^ (m+n) = u ^ m := by
    refine ⟨a,b-a,by omega,?_⟩
    rw [Nat.add_sub_of_le lt.le]
    exact congrArg (fun x : R => x.val) e.symm
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact aux _ _ lt eq
  exact aux _ _ gt eq.symm

/-- A class surviving spectral localization survives at a Hecke maximal
ideal above it, provided the powers of each spectral operator repeat
on this class. Only the annihilator of one class is involved. -/
theorem maximal_above_class {Z R : Type} [CommRing Z] [CommRing R]
    (f : Z →+* R) (p : Ideal Z) [hp : p.IsMaximal] (J : Ideal R)
    (live : J.comap f ≤ p)
    (repeatOn : ∀ z : Z, ∃ m n : ℕ, 0 < n ∧ f z ^ (m+n) - f z ^ m ∈ J) :
    ∃ M : Ideal R, M.IsMaximal ∧ M.comap f = p ∧ J ≤ M := by
  obtain ⟨Q,sub,prime,le⟩ := Ideal.exists_ideal_comap_le_prime p J live
  obtain ⟨M,max,inc⟩ := Ideal.exists_le_maximal Q prime.ne_top
  refine ⟨M,max,?_,sub.trans inc⟩
  symm
  apply hp.eq_of_le (Ideal.comap_ne_top f max.ne_top)
  intro z hz
  apply inc
  obtain ⟨m,n,pos,h⟩ := repeatOn z
  rw [pow_add,← mul_sub_one] at h
  rcases prime.mem_or_mem (sub h) with u | u
  · exact prime.mem_of_pow_mem m u
  have e : z^n - 1 ∈ p := le (by rw [Ideal.mem_comap,map_sub,map_pow,map_one]; exact u)
  have pow : z^n ∈ p := p.pow_mem_of_mem hz n pos
  exact (hp.ne_top ((Ideal.eq_top_iff_one _).mpr
    (by simpa only [sub_sub_cancel] using p.sub_mem pow e))).elim

end
end ACSP.Picard
