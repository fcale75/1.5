import ACSP.CurveDivisionLifts

/-! # The action on the full Tate space of the curve -/
namespace ACSP.Inversion.HamiltonCurve
open Module Filter Topology
open scoped Classical Matrix
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    {p : ℕ}

namespace DivisionBasis
variable (T : DivisionBasis k p)

variable [hp : Fact p.Prime]
local notation "O" => PadicInt.subring p


open Matrix

omit [CharP k 2] in
theorem equality (u v : (Fin 2 → ℚ_[p]) →+ Points k)
    (zero : ∀ y, (∀ i, y i ∈ O) → u y = v y)
    (gens : ∀ (n : ℕ) (i : Fin 2),
      u (Pi.single i (1/(p : ℚ_[p])^n)) = v (Pi.single i (1/(p : ℚ_[p])^n))) :
    ∀ y, u y = v y := by
  intro y
  obtain ⟨n,z,h⟩ := Arithmetic.HamiltonSplit.OddPlace.rational_parts y
  let a : Fin 2 → ℚ_[p] := fun i => z i / (p : ℚ_[p])^n
  have eq : a = ∑ i, z i • Pi.single i (1/(p : ℚ_[p])^n) := by
    refine (Finset.univ_sum_single a).symm.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    ext j
    by_cases e : j = i
    · subst j; simp [a,nsmul_eq_mul,div_eq_mul_inv]
    · simp [Pi.single_eq_of_ne e]
  have e : u a = v a := by rw [eq,map_sum,map_sum]; simp only [map_nsmul,gens]
  have d := zero (y-a) h
  rw [map_sub,map_sub,e] at d
  exact sub_left_inj.mp d

theorem lift [IsAlgClosed k] (odd : Odd p) (g : AddMonoid.End (Points k)) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℚ_[p], ∀ y, g (T.point y) = T.point (y ᵥ* M) := by
  obtain ⟨M,integral,rows⟩ := T.lift_rows odd g
  let L : (Fin 2 → ℚ_[p]) →+ (Fin 2 → ℚ_[p]) :=
    ⟨⟨fun y => y ᵥ* M,zero_vecMul M⟩,add_vecMul M⟩
  refine ⟨M,equality (g.comp T.point) (T.point.comp L) ?_ ?_⟩
  · intro y hy
    change g (T.point y) = T.point (y ᵥ* M)
    rw [(T.kernel _).mpr hy,map_zero,eq_comm,T.kernel]
    intro j
    change (∑ i, y i * M i j) ∈ O
    exact (O).sum_mem (fun i _ => (O).mul_mem (hy i) (integral i j))
  · intro n i
    change g (T.point (Pi.single i (1 / (p : ℚ_[p])^n))) = _
    rw [T.point_single]
    exact rows n i

open Arithmetic.HamiltonSplit

def prime_tate [IsAlgClosed k] (odd : Odd p) (w : Omega k) : PrimeTate w p where
  point := T.point
  kernel := T.kernel
  M := (T.lift odd w.left.endomorphism).choose
  N := (T.lift odd w.right.endomorphism).choose
  left := (T.lift odd w.left.endomorphism).choose_spec
  right := (T.lift odd w.right.endomorphism).choose_spec

def all_primes [IsAlgClosed k] (w : Omega k) : CurveTates w :=
  fun _ _ odd => (choose k odd).prime_tate odd w

end DivisionBasis
end
end ACSP.Inversion.HamiltonCurve
