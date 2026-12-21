import ACSP.Hecke
import Mathlib.LinearAlgebra.Span.Defs

/-! # A span of Hecke eigenvectors with some nonzero residual eigenvalue

No eigenbasis or formula for its denominators is required. Every
individual vector in the span involves a finite set of eigenvectors.
Remove one at a time, multiplying a residual vector by a nonzero scalar. -/
namespace ACSP.Hecke
open Module
noncomputable section
variable {R k K L V W Q : Type} [CommRing R] [Field k] [Field K]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module K W]
    (σ : R →+* k) (ι : R →+* K) (T : Q → End K W)


def unitSystems : Set W :=
  {x | ∃ a : Q → R, (∀ q, T q x = ι (a q) • x) ∧ ∃ q, σ (a q) ≠ 0}

variable (up : L →ₛₗ[ι] W) (red : L →ₛₗ[σ] V)
    (A : Q → End R L) (t : Q → End k V)

theorem eliminate_span (inj : Function.Injective up)
    (liftT : ∀ q x, up (A q x) = T q (up x))
    (redT : ∀ q x, red (A q x) = t q (red x))
    {x : L} (mem : up x ∈ Submodule.span K (unitSystems σ ι T))
    (kill : ∀ q, t q (red x) = 0) : red x = 0 := by
  classical
  obtain ⟨s,sub,h⟩ := Submodule.mem_span_finite_of_mem_span mem
  clear mem
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have e : up x = 0 := by simpa using h
    rw [inj (e.trans (map_zero up).symm),map_zero]
  | @insert y s _ ih =>
    obtain ⟨a,eq,q,nz⟩ := sub (show y ∈ insert y s from Finset.mem_insert_self _ _)
    let P : End K W := ι (a q) • LinearMap.id - T q
    have step : Submodule.span K (↑(insert y s : Finset W) : Set W) ≤
        (Submodule.span K (s : Set W)).comap P := by
      apply Submodule.span_le.mpr
      intro z hz
      change ι (a q) • z - T q z ∈ Submodule.span K (s : Set W)
      rcases Finset.mem_insert.mp hz with rfl|hs
      · rw [eq,sub_self]
        exact Submodule.zero_mem _
      obtain ⟨b,e,_⟩ := sub hz
      rw [e]
      have m := Submodule.subset_span (R := K) (s := (s : Set W)) hs
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ m) (Submodule.smul_mem _ _ m)
    let z := a q • x - A q x
    have hz : up z ∈ Submodule.span K (s : Set W) := by
      unfold z
      rw [map_sub,map_smulₛₗ,liftT]
      exact step h
    have rz : red z = σ (a q) • red x := by
      unfold z
      rw [map_sub,map_smulₛₗ,redT,kill,sub_zero]
    have vanish := ih (x := z) (fun i => by rw [rz,map_smul,kill,smul_zero])
      (fun _ hs => sub (Finset.mem_insert_of_mem hs)) hz
    rw [rz] at vanish
    exact (smul_eq_zero.mp vanish).resolve_left nz

end
end ACSP.Hecke
