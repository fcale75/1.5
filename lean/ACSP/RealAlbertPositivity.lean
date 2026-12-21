import ACSP.RealAlbertFiber
import ACSP.RealAlbertAxis

/-! # Positive definiteness at infinity and the stabilizer over each real completion -/
namespace ACSP.Cayley.Double
open Module Topology Hermitian NumberField Arithmetic Entries
open scoped Matrix Matrix.Norms.Elementwise TensorProduct LocalAlbert
noncomputable section
attribute [local instance] LocalAlbert.group

theorem zero_of_null {E : Type} [AddCommGroup E] [Module ℝ E]
    (q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (sym : ∀ x y, q x y = q y x)
    (nn : ∀ x, 0 ≤ q x x) {x : E} (hx : q x x = 0) (y : E) : q x y = 0 := by
  by_contra ne
  let t := -(1 + q y y) / (2 * q x y)
  have e : q (t • x + y) (t • x + y) = -1 := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      hx,sym y x]
    unfold t
    field_simp
    ring
  have h := nn (t • x + y)
  rw [e] at h
  norm_num at h

namespace RealFiber
variable {F V : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    (M : Composition F V) (τ : F →+* ℝ) (pos : ∀ x : V, x ≠ 0 → 0 < τ (M.norm x))

local notation "T" => completed M τ

theorem real_dense : DenseRange (T).e.ι := by
  let _ := τ.toAlgebra
  exact Composition.Tensor.image_dense (V := V) ℝ (real_dense_albert τ)

include pos in
theorem norm_nonnegative (x : (T).O) : 0 ≤ (T).N.norm x := by
  have ct : Continuous (T).N.norm := by
    have c := (Corner.continuous_corner_form (T).N).comp
      ((continuous_const (y := (0:ℝ))).prodMk (continuous_id (X := (T).O)))
    simpa only [Function.comp_def,id_eq,Corner.form_self,zero_pow (by decide : 2 ≠ 0),zero_add] using c
  refine closure_minimal (s := Set.range (T).e.ι) ?_ (isClosed_le continuous_const ct) (real_dense M τ x)
  rintro _ ⟨y,rfl⟩
  change 0 ≤ (T).N.norm ((T).e.ι y)
  rw [← (T).e.norm]
  by_cases hy : y = 0
  · rw [hy,show M.norm 0 = 0 by simpa using M.norm_smul 0 0,map_zero]
  exact (pos _ hy).le

include pos in
theorem norm_positive (x : (T).O) (nx : x ≠ 0) : 0 < (T).N.norm x := by
  refine lt_of_le_of_ne (norm_nonnegative M τ pos x) ?_
  intro h
  have ani (y) (hy : y ≠ 0) : M.norm y ≠ 0 := (map_ne_zero τ).mp (pos y hy).ne'
  apply nx
  apply (T).e.nondegenerate (T).dim (Composition.trace_regular ani)
  intro y
  have nn (v) : 0 ≤ Corner.form (T).N v v := by
    rw [Corner.form_self]
    exact add_nonneg (sq_nonneg _) (norm_nonnegative M τ pos _)
  have z : Corner.form (T).N (0,x) (0,x) = 0 := by rw [Corner.form_self,← h]; norm_num
  have k := zero_of_null _ (Corner.form_symm (T).N) nn z (0,star y)
  change 0*0 + (T).N.re (x * star (star y)) = 0 at k
  simpa using k

include pos in
theorem stabilizer_simply (dim : finrank F V = 8) (d : Fˣ) :
    SimplyConnectedSpace {g : (T).points d // g.val (axisIn 2 1) = axisIn 2 1} :=
  Corner.last_axis_simply _ _ (T).N ((T).dim.symm.trans dim) (norm_positive M τ pos)

end RealFiber
end
end ACSP.Cayley.Double
