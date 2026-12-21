import ACSP.WeightFiltration

/-! # Solving the two opposite filtration conditions -/
namespace ACSP.Detection
open Module Filter Topology IsUltrametricDist
noncomputable section
variable {G K : Type} [Group G] [TopologicalSpace G] [NontriviallyNormedField K]
    {τ : Kˣ →* G}

namespace WeightGroups

variable {I V : Type} [NormedAddCommGroup V] [NormedSpace K V]

namespace Grading
variable (D : Grading τ I V)


variable [Fintype I]

/-- Replace the selected rows of the identity by those of the action of g. -/
def rows (g : G) (s : I → Bool) : V →ₗ[K] V :=
  ∑ i, ((D.coord i).comp (if s i then (D.act g).toLinearMap else LinearMap.id)).smulRight
    (D.b i)

theorem row (g : G) (s : I → Bool) (i : I) (v : V) :
    D.coord i (D.rows g s v) =
      if s i then D.coord i (D.act g v) else D.coord i v := by
  classical
  simp only [rows,LinearMap.sum_apply,map_sum,LinearMap.smulRight_apply,
    LinearMap.comp_apply,map_smul,D.coord_basis,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  split <;> rfl

theorem rows_one (s : I → Bool) : D.rows 1 s = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply D.b.ext_elem
  intro i
  change D.coord i (D.rows 1 s x) = D.coord i x
  rw [D.row,map_one]
  split <;> rfl

def Good (g : G) : Prop := ∀ s, Function.Bijective (D.rows g s)

def cut (n : ℤ) (i : I) : Bool := decide (D.w i < n)

def lift {g : G} (h : D.Good g) (n : ℤ) : V ≃ₗ[K] V :=
  (LinearEquiv.ofBijective _ (h (D.cut n))).symm

theorem lifted {g : G} (h : D.Good g) (n : ℤ) (x : V) :
    D.rows g (D.cut n) (D.lift h n x) = x :=
  (LinearEquiv.ofBijective _ (h (D.cut n))).apply_symm_apply x

theorem lower {g : G} (h : D.Good g) (n : ℤ) (x : V) :
    D.lift h n x - x ∈ D.fil (n-1) := by
  intro i hi
  have eq := congrArg (D.coord i) (D.lifted h n x)
  rw [D.row,ite_eq_right (by simp [cut]; omega)] at eq
  rw [map_sub,eq,sub_self]

theorem upper {g : G} (h : D.Good g) (n : ℤ) {x : V} (hx : x ∈ D.opposite.fil (-n)) :
    D.act g (D.lift h n x) ∈ D.opposite.fil (-n) := by
  intro i hi
  change -n < -D.w i at hi
  have eq := congrArg (D.coord i) (D.lifted h n x)
  rw [D.row,ite_eq_left (by simp [cut]; omega)] at eq
  exact eq.trans (hx i hi)

theorem unique {g : G} (h : D.Good g) (n : ℤ) {x y : V} (hx : x ∈ D.opposite.fil (-n))
    (low : y-x ∈ D.fil (n-1)) (high : D.act g y ∈ D.opposite.fil (-n)) :
    D.lift h n x = y := by
  apply (h (D.cut n)).injective
  rw [D.lifted]
  apply D.b.ext_elem
  intro i
  change D.coord i x = D.coord i (D.rows g (D.cut n) y)
  rw [D.row]
  split
  · next e =>
      have le : -n < -D.w i := by simp [cut] at e; omega
      exact (hx i le).trans (high i le).symm
  · next e =>
      have le : n-1 < D.w i := by simp [cut] at e; omega
      exact (sub_eq_zero.mp ((map_sub (D.coord i) y x).symm.trans (low i le))).symm

end Grading
end WeightGroups
end
end ACSP.Detection
