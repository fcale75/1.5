import ACSP.IndependentParameters
import ACSP.SquareClasses
import Mathlib.Topology.Instances.Matrix

/-!
# Choosing a quaternion by approximation at two places

At the specified place r keep the quaternion in a chosen open set and
keep its norm in its original square class. At a fresh split place use
a diagonal matrix whose determinant, multiplied by the fixed factor
in the quadratic parameter, is a uniformizer.
-/
namespace ACSP.Quadratic
open Filter Topology Matrix
noncomputable section
variable {D A K P F : Type*} [DivisionRing D] [TopologicalSpace A]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [NontriviallyNormedField P] [CharZero P] [CompleteSpace P] [Field F]

def Admissible (r : D → A) (N : A → K) (U : Set A) (x : A) (β : Dˣ) : Prop :=
  r β ∈ U ∧ ∃ u : K, u ≠ 0 ∧ N (r β) = N x * u^2

theorem prescribe (r : D → A) (N : A → K) {U : Set A} {x : A} (near : U ∈ 𝓝 x)
    (ct : ContinuousAt N x) (nz : N x ≠ 0)
    (s : D →+* Matrix (Fin 2) (Fin 2) P) (dense : DenseRange fun y => (r y,s y))
    (c π : Pˣ) (w : Pˣ →* Multiplicative ℤ) (one : (w π).toAdd = 1)
    (a : Dˣ → Fˣ) (v : Fˣ →* Multiplicative ℤ)
    (compat : ∀ β : Dˣ, ∃ z : Pˣ, (z:P) = c * (s β).det ∧ v (a β) = w z) :
    ∃ β : Dˣ, Admissible r N U x β ∧ ¬Even (v (a β)).toAdd := by
  let y : Matrix (Fin 2) (Fin 2) P := !![(π:P) / c, 0; 0, 1]
  let f := fun z : Matrix (Fin 2) (Fin 2) P => (c:P) * z.det
  have fy : f y = π := by simp [y,f,det_fin_two, mul_div_cancel₀ _ c.ne_zero]
  have cf : Continuous f := continuous_const.mul continuous_id.matrix_det
  have nearR := (show ∀ᶠ z in 𝓝 x, z ∈ U from near).and
    (ct.tendsto.eventually (LocalPower.square_near nz))
  have nearS := (cf.tendsto y).eventually (fy.symm ▸ LocalPower.square_near π.ne_zero)
  obtain ⟨_,⟨hr,hs⟩,b,rfl⟩ := mem_closure_iff_nhds.mp (dense (x,y)) _
    (prod_mem_nhds nearR nearS)
  obtain ⟨u,hu,he⟩ := hs
  rw [fy] at he
  change f (s b) = (π:P) * u^2 at he
  have hb : b ≠ 0 := by
    intro eq
    have nonzero := mul_ne_zero π.ne_zero (pow_ne_zero 2 hu)
    apply nonzero
    rw [← he,eq,map_zero]
    simp [f]
  let β := Units.mk0 b hb
  refine ⟨β,hr,?_⟩
  obtain ⟨z,hz,eq⟩ := compat β
  have ez : z = π * (Units.mk0 u hu)^2 := Units.ext (by
    rw [sq,Units.val_mul,Units.val_mul]
    rw [sq] at he
    exact hz.trans he)
  rw [eq,ez,map_mul,map_pow,sq]
  let t := (w (Units.mk0 u hu)).toAdd
  change ¬Even ((w π).toAdd + (t + t))
  rw [one]
  rintro ⟨m,hm⟩
  omega

end
end ACSP.Quadratic
