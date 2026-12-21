import ACSP.CurveDivisionResidue

/-! # The additive map from the rational Tate space to points -/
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


def value (y : Fin 2 → ℚ_[p]) : Points k :=
  T.combine (represent y).choose (represent y).choose_spec.choose

theorem value_rep {y : Fin 2 → ℚ_[p]} {n : ℕ} {z : Fin 2 → ℤ} (h : Rep y n z) :
    T.value y = T.combine n z := by
  let m := (represent y).choose
  obtain ⟨u,a,e⟩ := Rep.raise T (represent y).choose_spec.choose_spec (le_max_left m n)
  obtain ⟨w,b,f⟩ := Rep.raise T h (le_max_right m n)
  exact e.symm.trans ((Rep.unique_at T a b).trans f)

theorem value_kernel (y : Fin 2 → ℚ_[p]) : T.value y = 0 ↔ ∀ i, y i ∈ O :=
  Rep.integral T (represent y).choose_spec.choose_spec

def point : (Fin 2 → ℚ_[p]) →+ Points k where
  toFun := T.value
  map_zero' := (T.value_kernel 0).mpr (fun _ => (O).zero_mem)
  map_add' x y := by
    obtain ⟨n,z,h⟩ := represent x
    obtain ⟨m,w,g⟩ := represent y
    obtain ⟨u,a,_⟩ := Rep.raise T h (le_max_left n m)
    obtain ⟨v,b,_⟩ := Rep.raise T g (le_max_right n m)
    rw [T.value_rep (a.add b),T.value_rep a,T.value_rep b,map_add]

theorem point_rep {y : Fin 2 → ℚ_[p]} {n : ℕ} {z : Fin 2 → ℤ} (h : Rep y n z) :
    T.point y = T.combine n z := T.value_rep h

theorem kernel (y : Fin 2 → ℚ_[p]) : T.point y = 0 ↔ ∀ i, y i ∈ O := T.value_kernel y

theorem point_single (n : ℕ) (i : Fin 2) :
    T.point (Pi.single i (1 / (p : ℚ_[p])^n)) = T.e n i := by
  have h : Rep (Pi.single i (1 / (p : ℚ_[p])^n)) n (Pi.single i 1) := by
    intro j
    by_cases eq : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne eq]
  rw [T.point_rep h]
  fin_cases i <;> simp [combine]

end DivisionBasis
end
end ACSP.Inversion.HamiltonCurve
