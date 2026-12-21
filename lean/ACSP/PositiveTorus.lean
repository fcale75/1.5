import ACSP.SplitReflection
import ACSP.CoordinateWeyl
import ACSP.DiagonalForm

/-!
# The auxiliary torus inside the split special unitary group

On the two positive coordinates take r and r⁻¹. Exchanging just the
second symplectic pair changes the latter eigenvalue to r. The
coordinate subgroup uses a single r and needs no exchange.
-/
namespace ACSP.Detection
open Matrix Sp Hermitian.QuaternionModel Filter Topology
open scoped Matrix
noncomputable section
variable {P : Type*} [Field P] (r : Pˣ)

def positivePair : SpecialLinearGroup (Fin 3) P :=
  ⟨(gramMatrix ![1,r,r⁻¹]).val,by
    change (diagonal (fun i : Fin 3 => (![1,r,r⁻¹] i).val)).det = _
    rw [det_diagonal,Fin.prod_univ_three]
    simp⟩

theorem turn_pair :
    exchange P 2 * levi (gramMatrix ![1,r,r]) * (exchange P 2)⁻¹ =
      levi (SpecialLinearGroup.toGL (positivePair r)) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  rw [Submonoid.coe_mul,Submonoid.coe_mul,exchange_matrix]
  let D := single (2 : Fin 3) (2 : Fin 3) (1:P)
  let A := gramMatrix ![1,r,r]
  let B := gramMatrix ![1,r,r⁻¹]
  have eq : SpecialLinearGroup.toGL (positivePair r) = B := Units.ext rfl
  rw [eq]
  change fromBlocks (1-D) (-D) D (1-D) * fromBlocks A.val 0 0 A.invᵀ =
    fromBlocks B.val 0 0 B.invᵀ * fromBlocks (1-D) (-D) D (1-D)
  simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [D,A,B,gramMatrix,diagonal_mul,mul_diagonal]

variable [TopologicalSpace P] [IsTopologicalRing P] {E G : Type*} [Group E] [Group G]
    {p : E →* G} {v : Factor (GroupSp (Fin 3) P) G} {s t : E}

omit [IsTopologicalRing P] in
theorem unitary_torus (ne : r.val ≠ 1)
    (lim : Tendsto (fun n : ℕ => r.val^n) atTop (𝓝 0))
    (comm : Commute (p t) (p s))
    (eq : p t = v.incl (levi (SpecialLinearGroup.toGL (positivePair r)))) :
    SplitTorus p v s t := by
  refine ⟨comm,exchange P 2,gramMatrix ![1,r,r],fun i => (![1,r,r] i).val,
    by rw [turn_pair,eq],rfl,?_,1,ne⟩
  intro i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr lim
  · exact Or.inr lim

omit [IsTopologicalRing P] in
theorem coordinate_torus (ne : r.val ≠ 1)
    (lim : Tendsto (fun n : ℕ => r.val^n) atTop (𝓝 0))
    (comm : Commute (p t) (p s))
    (eq : p t = v.incl (levi (gramMatrix ![1,r,1]))) :
    SplitTorus p v s t := by
  refine ⟨comm,1,gramMatrix ![1,r,1],fun i => (![1,r,1] i).val,
    by simpa using eq,rfl,?_,1,ne⟩
  intro i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr lim
  · exact Or.inl rfl

end
end ACSP.Detection
