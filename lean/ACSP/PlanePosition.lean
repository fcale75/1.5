import ACSP.FinitePlaces
import ACSP.PlaneReflection
import ACSP.CoordinatePosition
import ACSP.UnitaryPosition

/-!
# Coordinate position for a quaternionic plane

Take the diagonal (d,1,1). The norm theorem is needed only to
represent a nonzero sum of two quaternion norms. The approximation
and the rational change of orthonormal basis are then automatic.
-/
namespace ACSP.Hermitian.QuaternionModel
open Filter Topology Detection Module
noncomputable section

variable {F D : Type} [Field F] [DivisionRing D] [Algebra F D] [StarRing D]
    (B : QuaternionModel F D) (d : Fin 3 → Fˣ)

def SumOfNorms (D : Type) [DivisionRing D] [StarRing D] : Prop :=
  ∀ x y : D, x * star x + y * star y ≠ 0 → Represented (x * star x + y * star y)

abbrev basis (D : Type) [DivisionRing D] := Pi.basisFun D (Fin 3)

theorem orthogonal {i j : Fin 3} (ne : i ≠ j) :
    (B.hermitian d).h (basis D i) (basis D j) = 0 := by
  rw [pair_axis]
  simp [basis,Pi.basisFun_apply,Ne.symm ne]

theorem normalized {i : Fin 3} (h : d i = 1) :
    (B.hermitian d).h (basis D i) (basis D i) = 1 := by
  rw [pair_axis]
  simp [basis,Pi.basisFun_apply,h]

theorem perpendicular_norm (h₁ : d 1 = 1) (h₂ : d 2 = 1)
    (norms : SumOfNorms D) (x : Fin 3 → D)
    (hx : (B.hermitian d).h (basis D 0) x = 0) (nz : (B.hermitian d).h x x ≠ 0) :
    Represented ((B.hermitian d).h x x) := by
  have e := (B.hermitian d).symm (basis D 0) x
  rw [hx,star_zero,pair_axis] at e
  have x₀ : x 0 = 0 := (mul_eq_zero.mp e).resolve_right
    ((d 0).isUnit.map (algebraMap F D)).ne_zero
  have eq : (B.hermitian d).h x x = x 1 * star (x 1) + x 2 * star (x 2) := by
    simp [hermitian,Fin.sum_univ_three,x₀,h₁,h₂]
  rw [eq] at nz ⊢
  exact norms _ _ nz

theorem form_continuous [TopologicalSpace D] [IsTopologicalRing D] [ContinuousStar D] :
    Continuous (fun x : (Fin 3 → D) × (Fin 3 → D) => (B.hermitian d).h x.1 x.2) := by
  simp only [hermitian,Fin.sum_univ_three]
  fun_prop

variable {B d} [CharZero F] [CharZero D] {G E H R : Type} [Group E] [Group G] [Group H]
    [Group R] [TopologicalSpace G] {p : E →* G} {j : (B.hermitian d).group →* E}
    (q : Projection B d (p.comp j)) {φ : H →* E} {v : Factor R G}

theorem coordinate_at (h₁ : d 1 = 1) (h₂ : d 2 = 1) (norms : SumOfNorms D)
    (ct : Continuous v.part) {U : OpenSubgroup G} (supp : q.π.ker ≤ U.toSubgroup)
    (aux : q.π.ker ≤ v.part.ker)
    (coord : ∀ g : (B.hermitian d).group, g.val (basis D 2) = basis D 2 → j g ∈ φ.range) :
    CoordinatePosition j p φ v (j (B.basePoint d)) U := by
  let := q.places.topology
  have := topology_ring q.places.inducing
  have := topology_star q.places.inducing q.places.st
  have := topology_inv q.places.inducing
  have := q.places.nondiscrete
  have := q.places.embedding.t1Space
  refine Form.coordinate_position (B.form_continuous d) (B.first_norm d)
    (B.orthogonal d (i := 0) (j := 1) (by decide)) (B.normalized d h₁)
    (B.perpendicular_norm d h₁ h₂ norms) q.places.approximation q.op q.ct ct q.matrix
    supp aux ?_ ?_
  · intro x hx
    rw [basePoint,Form.point_apply,Form.flip_perp hx]
  intro g hg
  exact coord g (hg (basis D 2) (B.orthogonal d (by decide)) (B.orthogonal d (by decide)))

end
end ACSP.Hermitian.QuaternionModel
