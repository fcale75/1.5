import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Completing one unit vector by an explicit isometry

Use left modules, equivalently the opposite algebra for the right-module
convention in the paper. Our Hermitian form is linear in its first argument.
For unit vectors u,v put w=u+v and c=(1+h(u,v))⁻¹. The map
    x ↦ x - (h(x,w)c)w
takes u to -v. Compose it with the inverse of the same map at v=u.
No choice of bases in the perpendicular is required.
-/
namespace ACSP.Hermitian

variable {D V : Type*} [Ring D] [StarRing D] [AddCommGroup V] [Module D V]

structure Form (D V : Type*) [Ring D] [StarRing D] [AddCommGroup V] [Module D V] where
  h : V → V → D
  add : ∀ x y z, h (x+y) z = h x z + h y z
  mul : ∀ a x y, h (a • x) y = a * h x y
  symm : ∀ x y, h y x = star (h x y)

namespace Form
variable (H : Form D V)

theorem add_right (x y z : V) : H.h x (y+z) = H.h x y + H.h x z := by
  rw [H.symm (y+z),H.add,star_add,← H.symm,← H.symm]

theorem sub_left (x y z : V) : H.h (x-y) z = H.h x z - H.h y z := by
  rw [eq_sub_iff_add_eq,← H.add,sub_add_cancel]

theorem sub_right (x y z : V) : H.h x (y-z) = H.h x y - H.h x z := by
  rw [eq_sub_iff_add_eq,← H.add_right,sub_add_cancel]

theorem mul_right (a : D) (x y : V) : H.h x (a • y) = H.h x y * star a := by
  rw [H.symm (a • y),H.mul,star_mul,← H.symm]

def step (w : V) (c : D) : V →ₗ[D] V where
  toFun x := x - (H.h x w * c) • w
  map_add' := by
    intro x y
    rw [H.add,add_mul,add_smul]
    abel
  map_smul' := by
    intro a x
    simp only [H.mul,RingHom.id_apply,smul_sub,mul_assoc,mul_smul]

theorem adjoint (w : V) (c : D) (x y : V) :
    H.h (H.step w c x) y = H.h x (H.step w (star c) y) := by
  change H.h (x - (H.h x w * c) • w) y =
    H.h x (y - (H.h y w * star c) • w)
  rw [H.sub_left,H.mul,H.sub_right,H.mul_right,star_mul,star_star,← H.symm,mul_assoc]

/-- Both left and right inverses are used so the formula also applies
after base change to a matrix algebra. -/
structure Parameter (w : V) (a c : D) : Prop where
  norm : H.h w w = a + star a
  left : c*a = 1
  right : a*c = 1

variable {H} {w : V} {a c : D}

theorem Parameter.conj (h : H.Parameter w a c) :
    H.Parameter w (star a) (star c) := by
  exact ⟨by rw [h.norm,star_star,add_comm], by simpa using congrArg star h.right,
    by simpa using congrArg star h.left⟩

theorem undo (h : H.Parameter w a c) (x : V) :
    H.step w (star c) (H.step w c x) = x := by
  have e : H.h (H.step w c x) w * star c = -(H.h x w * c) := by
    change H.h (x - (H.h x w * c) • w) w * star c = _
    rw [H.sub_left,H.mul,h.norm,mul_add,mul_assoc _ c a,h.left,mul_one,
      sub_add_cancel_left,neg_mul,mul_assoc _ (star a),h.conj.right,mul_one]
  change H.step w c x - (H.h (H.step w c x) w * star c) • w = x
  rw [e,neg_smul]
  change x - (H.h x w * c) • w - -((H.h x w * c) • w) = x
  abel

def isometry (h : H.Parameter w a c) : V ≃ₗ[D] V :=
  LinearEquiv.ofLinearMap (H.step w c) (H.step w (star c))
    (LinearMap.ext fun x => by simpa using undo h.conj x) (LinearMap.ext (undo h))

theorem preserves (h : H.Parameter w a c) (x y : V) :
    H.h (isometry h x) (isometry h y) = H.h x y := by
  change H.h (H.step w c x) (H.step w c y) = _
  rw [H.adjoint,undo h]

variable {u v : V} {d : D}

theorem parameter (hu : H.h u u = 1) (hv : H.h v v = 1)
    (lc : c * (1 + H.h u v) = 1) (rc : (1 + H.h u v) * c = 1) :
    H.Parameter (u+v) (1 + H.h u v) c := by
  refine ⟨?_,lc,rc⟩
  rw [H.add,H.add_right,H.add_right,hu,hv,H.symm u v,star_add,star_one,add_comm (star _)]

theorem takes_unit (hu : H.h u u = 1) (hv : H.h v v = 1)
    (lc : c * (1 + H.h u v) = 1) (rc : (1 + H.h u v) * c = 1) :
    isometry (parameter hu hv lc rc) u = -v := by
  change u - (H.h u (u+v) * c) • (u+v) = -v
  rw [H.add_right,hu,rc,one_smul]
  abel

/-- Normalize the family to be the identity when v=u. -/
def carry (hu : H.h u u = 1) (hv : H.h v v = 1)
    (ld : d * (1 + H.h u u) = 1) (rd : (1 + H.h u u) * d = 1)
    (lc : c * (1 + H.h u v) = 1) (rc : (1 + H.h u v) * c = 1) : V ≃ₗ[D] V :=
  (isometry (parameter hu hu ld rd)).symm.trans (isometry (parameter hu hv lc rc))

theorem carry_apply (hu : H.h u u = 1) (hv : H.h v v = 1)
    (ld : d * (1 + H.h u u) = 1) (rd : (1 + H.h u u) * d = 1)
    (lc : c * (1 + H.h u v) = 1) (rc : (1 + H.h u v) * c = 1) :
    carry hu hv ld rd lc rc u = v := by
  have eq : (isometry (parameter hu hu ld rd)).symm u = -u := by
    apply (isometry (parameter hu hu ld rd)).injective
    rw [LinearEquiv.apply_symm_apply,map_neg,takes_unit hu hu ld rd,neg_neg]
  rw [carry,LinearEquiv.trans_apply,eq,map_neg,takes_unit hu hv lc rc,neg_neg]

theorem carry_form (hu : H.h u u = 1) (hv : H.h v v = 1)
    (ld : d * (1 + H.h u u) = 1) (rd : (1 + H.h u u) * d = 1)
    (lc : c * (1 + H.h u v) = 1) (rc : (1 + H.h u v) * c = 1) (x y : V) :
    H.h (carry hu hv ld rd lc rc x) (carry hu hv ld rd lc rc y) = H.h x y := by
  simp only [carry,LinearEquiv.trans_apply,preserves]
  rw [← preserves (parameter hu hu ld rd)
    ((isometry (parameter hu hu ld rd)).symm x) ((isometry (parameter hu hu ld rd)).symm y),
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem fixes_perp (hu : H.h u u = 1) (hv : H.h v v = 1)
    (ld : d * (1 + H.h u u) = 1) (rd : (1 + H.h u u) * d = 1)
    (lc : c * (1 + H.h u v) = 1) (rc : (1 + H.h u v) * c = 1)
    {x : V} (a : H.h x u = 0) (b : H.h x v = 0) :
    carry hu hv ld rd lc rc x = x := by
  change H.step (u+v) c (H.step (u+u) (star d) x) = x
  simp [step,H.add_right,a,b]

open Filter Topology
variable [TopologicalSpace D] [TopologicalSpace V] [IsTopologicalRing D]
    [IsTopologicalAddGroup V] [ContinuousSMul D V]

theorem tends_to_identity {ι : Type*} {l : Filter ι} {y : ι → V} {b : ι → D}
    (cont : ∀ x, Continuous (H.h x)) (hu : H.h u u = 1) (hy : ∀ i, H.h (y i) (y i) = 1)
    (ld : d * (1 + H.h u u) = 1) (rd : (1 + H.h u u) * d = 1)
    (lc : ∀ i, b i * (1 + H.h u (y i)) = 1) (rc : ∀ i, (1 + H.h u (y i)) * b i = 1)
    (ty : Tendsto y l (𝓝 u)) (tb : Tendsto b l (𝓝 d)) (x : V) :
    Tendsto (fun i => carry hu (hy i) ld rd (lc i) (rc i) x) l (𝓝 x) := by
  let z := (isometry (parameter hu hu ld rd)).symm x
  have tw : Tendsto (fun i => u + y i) l (𝓝 (u+u)) := tendsto_const_nhds.add ty
  have pair := (cont z).continuousAt.tendsto.comp tw
  have lim : Tendsto (fun i => H.step (u+y i) (b i) z) l (𝓝 (H.step (u+u) d z)) :=
    tendsto_const_nhds.sub ((pair.mul tb).smul tw)
  have eq : H.step (u+u) d z = x := (isometry (parameter hu hu ld rd)).apply_symm_apply x
  rw [eq] at lim
  exact lim

end Form
end ACSP.Hermitian
