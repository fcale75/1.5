import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Data.Fintype.Basic

/-!
# Lifting an annihilated Hecke vector

An integral lattice L has a separating family of simultaneous eigenfunctionals
after extension to characteristic zero. The reduction of v is nonzero and
annihilated by every good Hecke operator. A finite product of operators
λᵢ(q) - T_q now selects a characteristic-zero system occurring in v for which
all the eigenvalues vanish after reduction. No diagonalization modulo the
residue characteristic is required.
-/
namespace ACSP.Hecke

variable {R k L V Q I K : Type*} [CommRing R] [Field k] [Field K]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module k V]

/-- Q can be infinite. Only the family I of coordinates must be finite.
The two scalar maps are the residue map and inclusion into characteristic zero.
Coordinate functionals need not be integral on the chosen lattice. -/
theorem find_system [Finite I] (σ : R →+* k) (ι : R →+* K)
    (red : L →ₛₗ[σ] V) (T : Q → L →ₗ[R] L) (t : Q → V →ₗ[k] V)
    (reduce : ∀ q z, red (T q z) = t q (red z))
    (coord : I → L →ₛₗ[ι] K) (eig : I → Q → R)
    (eigen : ∀ i q z, coord i (T q z) = ι (eig i q) * coord i z)
    (sep : ∀ z, (∀ i, coord i z = 0) → z = 0)
    (v : L) (nonzero : red v ≠ 0) (killed : ∀ q, t q (red v) = 0) :
    ∃ i, coord i v ≠ 0 ∧ ∀ q, σ (eig i q) = 0 := by
  classical
  by_contra bad
  have build (S : Finset I) : ∃ w, red w ≠ 0 ∧ (∀ q, t q (red w) = 0) ∧
      ∀ i, i ∈ S ∨ coord i v = 0 → coord i w = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨v, nonzero, killed, fun _ h => h.resolve_left (Finset.notMem_empty _)⟩
    | @insert i S _ ih =>
      obtain ⟨w,hw,kw,zw⟩ := ih
      by_cases h : coord i v = 0
      · refine ⟨w,hw,kw,?_⟩
        intro j hj
        rcases hj with hj|hj
        · rcases Finset.mem_insert.mp hj with rfl|mem
          · exact zw _ (.inr h)
          · exact zw _ (.inl mem)
        exact zw _ (.inr hj)
      obtain ⟨q,hq⟩ := not_forall.mp (show ¬ ∀ q, σ (eig i q) = 0 from
        fun all => bad ⟨i,h,all⟩)
      let w' := eig i q • w - T q w
      have rw' : red w' = σ (eig i q) • red w := by
        unfold w'
        rw [map_sub, map_smulₛₗ, reduce, kw, sub_zero]
      refine ⟨w', ?_, ?_, ?_⟩
      · rw [rw']
        intro van
        apply hw
        calc
          red w = (σ (eig i q))⁻¹ • σ (eig i q) • red w :=
            (inv_smul_smul₀ hq _).symm
          _ = 0 := by rw [van, smul_zero]
      · intro q'
        rw [rw', map_smul, kw, smul_zero]
      · intro j hj
        unfold w'
        rw [map_sub, map_smulₛₗ, smul_eq_mul, eigen]
        by_cases eq : j = i
        · subst j; exact sub_self _
        have old : j ∈ S ∨ coord j v = 0 :=
          hj.imp_left (fun hj => (Finset.mem_insert.mp hj).resolve_left eq)
        rw [zw j old, mul_zero, mul_zero, sub_zero]
  let _ := Fintype.ofFinite I
  obtain ⟨w,hw,_,zw⟩ := build Finset.univ
  exact hw (by rw [sep w (fun j => zw j (.inl (Finset.mem_univ j))), map_zero])

end ACSP.Hecke
