import ACSP.HurwitzMatrixCoordinates
import ACSP.HurwitzMatrixRelations

/-!
# The translation exponents in the arithmetic group

The upper right entry may have quadratic terms. First read the four
horizontal exponents from the entry below it. Once those vanish, the
remaining entry has only the three vertical coordinates.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion
open ACSP.Hurwitz.Words.Thirteen

theorem horiz_coord (a b c d : ℤ) :
    a • (1 : Q) + b • i + c • j + d • σ = coord a b c d := by
  apply Quaternion.ext <;> simp [coord,i,j,σ,zsmul_eq_mul] <;> ring

theorem vert_coord {u v w : ℤ} (e : u • i + v • j + w • k = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have a := congrArg QuaternionAlgebra.imI e
  have b := congrArg QuaternionAlgebra.imJ e
  have c := congrArg QuaternionAlgebra.imK e
  simp [i,j,k,zsmul_eq_mul] at a b c
  exact ⟨a,b,c⟩

theorem diagonal_rotation (l : Cusp) (hl : l ∈ Subgroup.closure rotationsSet) :
    Diag (cusp l) := by
  induction hl using Subgroup.closure_induction with
  | mem x hx =>
    simp only [rotationsSet,R,C,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl)
    · rw [cusp,show vertex.i = PresentedGroup.of 0 from rfl,cusp_gen]
      exact ⟨lifts.i,rfl,1,i,rfl⟩
    · rw [cusp,show vertex.r = PresentedGroup.of 1 from rfl,cusp_gen]
      exact ⟨lifts.r,rfl,1,σ,rfl⟩
    · rw [cusp,show vertex.u = PresentedGroup.of 2 from rfl,cusp_gen]
      exact ⟨lifts.u,rfl,i,i,rfl⟩
    · rw [cusp,show vertex.c = PresentedGroup.of 3 from rfl,cusp_gen]
      exact ⟨lifts.c,rfl,σ,σ,rfl⟩
  | one => rw [map_one]; exact ⟨1,map_one _,1,1,D_one.symm⟩
  | mul a b _ _ ha hb => rw [map_mul]; exact ha.mul hb
  | inv a _ ha => rw [map_inv]; exact ha.inv

theorem central_word (u v w : ℤ) :
    Trans (cusp (vertex.p ^ u * vertex.q ^ v * vertex.k ^ w)) 0
      (u • i + v • j + w • k) := by
  have h0 : Trans (cusp vertex.p) 0 i := by
    rw [cusp,show vertex.p = PresentedGroup.of 9 from rfl,cusp_gen]
    exact ⟨lifts.p,rfl,rfl⟩
  have h1 : Trans (cusp vertex.q) 0 j := by
    rw [cusp,show vertex.q = PresentedGroup.of 10 from rfl,cusp_gen]
    exact ⟨lifts.q,rfl,rfl⟩
  have h2 : Trans (cusp vertex.k) 0 k := by
    rw [cusp,show vertex.k = PresentedGroup.of 11 from rfl,cusp_gen]
    exact ⟨lifts.k,rfl,rfl⟩
  rw [map_mul,map_mul,map_zpow,map_zpow,map_zpow]
  exact ((h0.central_zpow (by decide +kernel) u).central_mul
    (h1.central_zpow (by decide +kernel) v)).central_mul (h2.central_zpow (by decide +kernel) w)

theorem translation_word (a b c d u v w : ℤ) :
    Horiz (cusp (wordN a b c d u v w)) (coord a b c d) := by
  have h0 : Horiz (cusp vertex.t) 1 := by
    rw [cusp,show vertex.t = PresentedGroup.of 4 from rfl,cusp_gen]
    exact ⟨σ^2,lifts.t,rfl,rfl⟩
  have h1 : Horiz (cusp vertex.ti) i := by
    rw [cusp,show vertex.ti = PresentedGroup.of 5 from rfl,cusp_gen]
    exact ⟨σ^2,lifts.ti,rfl,rfl⟩
  have h2 : Horiz (cusp vertex.tj) j := by
    rw [cusp,show vertex.tj = PresentedGroup.of 6 from rfl,cusp_gen]
    exact ⟨σ^2,lifts.tj,rfl,rfl⟩
  have h3 : Horiz (cusp vertex.ts) σ := by
    rw [cusp,show vertex.ts = PresentedGroup.of 8 from rfl,cusp_gen]
    exact ⟨σ^2,lifts.ts,rfl,rfl⟩
  have first := (((h0.zpow a).mul (h1.zpow b)).mul (h2.zpow c)).mul (h3.zpow d)
  have last : Horiz (cusp (vertex.p ^ u * vertex.q ^ v * vertex.k ^ w)) 0 :=
    ⟨_,central_word _ _ _⟩
  have both := first.mul last
  rw [add_zero,horiz_coord] at both
  simp only [wordN,map_mul,map_zpow,mul_assoc] at both ⊢
  exact both

theorem faithful_from_rotations
    (points : Fin 288 → Projective) (distinct : Function.Injective points)
    (realized : ∀ j, ∃ l ∈ Subgroup.closure rotationsSet, cusp l = points j) :
    Function.Injective cusp := by
  apply faithful_of_coordinates cusp points distinct realized
  · intro a b c d u v w l hl e
    obtain ⟨_,s⟩ := translation_word a b c d u v w
    exact coord_zero (s.zero (diagonal_rotation l hl) e).1
  intro u v w l hl e
  exact vert_coord ((central_word u v w).zero (diagonal_rotation l hl) e).2

end
end ACSP.Hurwitz.Arithmetic
