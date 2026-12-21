import ACSP.AlbertAxis

/-! # A split cocharacter of the group of rotations -/
namespace ACSP.Cayley.Double
open Matrix Hermitian
open scoped Matrix
noncomputable section
variable {K D : Type} [Field K] [CharZero K] [Ring D] [StarRing D] [Algebra K D]
    (B : QuaternionModel K D) {d : Kˣ} {r : K}

/-- The coefficients of the rotation with eigenvalues u and u⁻¹. -/
def rotA (u : Kˣ) := ((u:K) + (u:K)⁻¹)/2
def rotB (r : K) (u : Kˣ) := ((u:K) - (u:K)⁻¹)/(2*r)

omit [CharZero K] in
theorem root_ne (h : r^2 = -(d:K)) : r ≠ 0 := by
  intro e
  rw [e,zero_pow (by decide : 2 ≠ 0)] at h
  exact (neg_ne_zero.mpr d.ne_zero) h.symm

theorem circle (h : r^2 = -(d:K)) (u : Kˣ) :
    rotA u ^ 2 + (d:K) * rotB r u ^ 2 = 1 := by
  have nr := root_ne h
  rw [show (d:K) = -r^2 by rw [h,neg_neg]]
  unfold rotA rotB
  field_simp
  ring

theorem rotA_mul (h : r^2 = -(d:K)) (u v : Kˣ) :
    rotA (u*v) = rotA u * rotA v - (d:K) * rotB r u * rotB r v := by
  have nr := root_ne h
  rw [show (d:K) = -r^2 by rw [h,neg_neg]]
  unfold rotA rotB
  rw [Units.val_mul]
  field_simp
  ring

theorem rotB_mul (u v : Kˣ) :
    rotB r (u*v) = rotB r u * rotA v + rotA u * rotB r v := by
  by_cases nr : r = 0
  · simp [nr,rotB]
  unfold rotA rotB
  rw [Units.val_mul]
  field_simp
  ring

theorem rot_mul (h : r^2 = -(d:K)) (u v : Kˣ) :
    rot (d:K) (rotA (u*v)) (rotB r (u*v)) =
      rot (d:K) (rotA u) (rotB r u) * rot (d:K) (rotA v) (rotB r v) := by
  rw [rotA_mul h,rotB_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

def splitRotation (h : r^2 = -(d:K)) : Kˣ →* isometries (gram (D := D) (d:K)) where
  toFun u := localRotation B (circle h u)
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change over D (rot (d:K) (rotA (1:Kˣ)) (rotB r 1)) = 1
    have e : rot (d:K) (rotA (1:Kˣ)) (rotB r 1) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [rot,rotA,rotB,Matrix.one_apply]
    rw [e,map_one]
  map_mul' u v := by
    apply Subtype.ext
    apply Units.ext
    change over D (rot (d:K) (rotA (u*v)) (rotB r (u*v))) =
      over D (rot (d:K) (rotA u) (rotB r u)) * over D (rot (d:K) (rotA v) (rotB r v))
    rw [rot_mul h,map_mul]

theorem rotation_noncentral (h : r^2 = -(d:K)) (u : Kˣ) (ne : (u:K) ≠ 1) :
    ¬ Commute (exchange (D := D) d) (splitRotation B h u) := by
  intro c
  have a := congrArg (fun g => g.val.val 1 0) c.eq
  have b := congrArg (fun g => g.val.val 2 0) c.eq
  let R := over D (rot (d:K) (rotA u) (rotB r u))
  let X : Mat D := !![0,1,0;1,0,0;0,0,1]
  change (X * R) 1 0 = (R * X) 1 0 at a
  change (X * R) 2 0 = (R * X) 2 0 at b
  simp [R,X,over,rot,Matrix.mul_apply,Fin.sum_univ_three] at a b
  have nt : Nontrivial D := B.equiv.toEquiv.nontrivial
  have ca : rotA u = 1 := (algebraMap K D).injective (by rw [map_one]; exact a.symm)
  have cb : rotB r u = 0 := (algebraMap K D).injective (by rw [map_zero]; exact b.symm)
  have nr := root_ne h
  apply ne
  calc
    _ = rotA u + r * rotB r u := by unfold rotA rotB; field_simp; ring
    _ = 1 := by rw [ca,cb,mul_zero,add_zero]

end
end ACSP.Cayley.Double
