import ACSP.Projection
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Locality of an operator commuting with multipliers

At a point x each value of Tf only uses f on the points that the
multipliers cannot distinguish from x. A finite product of normalized
differences kills the support of f without changing the value of Tf
at x.
-/
namespace ACSP.Projection
variable {k X V : Type*} [Field k] [TopologicalSpace X] [AddCommGroup V] [Module k V]
    (val : V →ₗ[k] X → k) (T : V →ₗ[k] V)

def Distinguishes (x y : X) : Prop :=
  ∃ (m : X → k) (L : V →ₗ[k] V), IsLocallyConstant m ∧ m x ≠ m y ∧
    (∀ v z, val (L v) z = m z * val v z) ∧ ∀ v, T (L v) = L (T v)

theorem local_zero (inj : Function.Injective val) (x : X) (v : V)
    (cp : IsCompact (Function.support (val v)))
    (sep : ∀ y ∈ Function.support (val v), Distinguishes val T x y) :
    val (T v) x = 0 := by
  let cuts (A : Set X) := ∃ l : V → V,
    (∀ w, val (T (l w)) x = val (T w) x) ∧
    (∀ w z, val w z = 0 → val (l w) z = 0) ∧
    ∀ w z, z ∈ A → val (l w) z = 0
  have full : cuts (Function.support (val v)) := by
    refine cp.induction_on ⟨id,fun _ => rfl,fun _ _ h => h,by simp⟩ ?_ ?_ ?_
    · rintro A B sub ⟨l,h,e,q⟩
      exact ⟨l,h,e,fun w z hz => q w z (sub hz)⟩
    · rintro A B ⟨l,h,e,q⟩ ⟨r,i,b,d⟩
      refine ⟨l ∘ r,fun w => (h _).trans (i w),fun w z f => e _ _ (b w z f),?_⟩
      rintro w z (hz|hz)
      · exact q _ _ hz
      exact e _ _ (d _ _ hz)
    intro y hy
    obtain ⟨m,L,lc,ne,eval,comm⟩ := sep y hy
    let l := fun w => (m x - m y)⁻¹ • (L w - m y • w)
    have formula (w z) : val (l w) z = (m x - m y)⁻¹ * ((m z - m y) * val w z) := by
      simp only [l,map_smul,map_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,eval,sub_mul]
    refine ⟨{z | m z = m y},mem_nhdsWithin_of_mem_nhds
      ((lc.isOpen_fiber _).mem_nhds rfl),l,?_,?_,?_⟩
    · intro w
      have eq : T (l w) = l (T w) := by simp only [l,map_smul,map_sub,comm]
      rw [eq,formula,inv_mul_cancel_left₀ (sub_ne_zero.mpr ne)]
    · intro w z h
      rw [formula,h,mul_zero,mul_zero]
    intro w z h
    change m z = m y at h
    rw [formula,h,sub_self,zero_mul,mul_zero]
  obtain ⟨l,h,e,q⟩ := full
  have eq : l v = 0 := by
    apply inj
    rw [map_zero]
    funext z
    by_cases hz : val v z = 0
    · exact e _ _ hz
    exact q _ _ hz
  rw [← h,eq,map_zero,map_zero]
  rfl

end ACSP.Projection
