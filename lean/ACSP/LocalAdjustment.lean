import ACSP.LocalNorm
import ACSP.TwoAxes

/-!
# Moving a unit vector over a local quaternion algebra

The inverse of 1 + h(a,b) exists near a=b when a has length one.
The formula works also at a split place, where the quaternion algebra
has zero divisors. Allow both a and b and the argument of the operator
to vary. This is needed for the second change of basis.
-/
namespace ACSP.Hermitian.Form
open Filter Topology
variable {D V : Type*} [NormedRing D] [StarRing D] [AddCommGroup V] [Module D V]
    (H : Form D V)

noncomputable def adjust (a b x : V) :=
  H.step (a+b) (Ring.inverse (1 + H.h a b))
    (H.step (a+a) (star (Ring.inverse (1 + H.h a a))) x)

variable {H} {u a b : V}

theorem correct (two : IsUnit (2:D)) (ha : H.h a a = 1) (hb : H.h b b = 1)
    (un : IsUnit (1 + H.h a b)) :
    ∃ T : V ≃ₗ[D] V, (∀ x, T x = H.adjust a b x) ∧ H.Preserves T ∧ T a = b ∧
      ∀ x, H.h x a = 0 → H.h x b = 0 → T x = x := by
  have one : IsUnit (1 + H.h a a) := by rw [ha,one_add_one_eq_two]; exact two
  have ld := Ring.inverse_mul_cancel _ one
  have rd := Ring.mul_inverse_cancel _ one
  have lc := Ring.inverse_mul_cancel _ un
  have rc := Ring.mul_inverse_cancel _ un
  exact ⟨carry ha hb ld rd lc rc,fun _ => rfl,carry_form ha hb ld rd lc rc,
    carry_apply ha hb ld rd lc rc,fun _ => fixes_perp ha hb ld rd lc rc⟩

variable [CompleteSpace D] [ContinuousStar D] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul D V] (ct : Continuous (fun p : V × V => H.h p.1 p.2))
    (hu : H.h u u = 1) (two : IsUnit (2:D))
    {I : Type*} {l : Filter I} {v w x : I → V} {y : V}

omit [ContinuousStar D] [IsTopologicalAddGroup V] [ContinuousSMul D V] in
include ct hu two in
theorem nearby_unit (tv : Tendsto v l (𝓝 u)) (tw : Tendsto w l (𝓝 u)) :
    ∀ᶠ i in l, IsUnit (1 + H.h (v i) (w i)) := by
  have un : IsUnit (1 + H.h u u) := by rw [hu,one_add_one_eq_two]; exact two
  have t : Tendsto (fun i => 1 + H.h (v i) (w i)) l (𝓝 (1 + H.h u u)) :=
    tendsto_const_nhds.add ((ct.tendsto (u,u)).comp (tv.prodMk_nhds tw))
  exact t (Units.nhds un.unit)

include ct hu two in
theorem adjust_limit (tv : Tendsto v l (𝓝 u)) (tw : Tendsto w l (𝓝 u))
    (tx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => H.adjust (v i) (w i) (x i)) l (𝓝 y) := by
  have un : IsUnit (1 + H.h u u) := by rw [hu,one_add_one_eq_two]; exact two
  let c := Ring.inverse (1 + H.h u u)
  have coeff (b : I → V) (tb : Tendsto b l (𝓝 u)) :
      Tendsto (fun i => Ring.inverse (1 + H.h (v i) (b i))) l (𝓝 c) := by
    have t : Tendsto (fun i => 1 + H.h (v i) (b i)) l (𝓝 (1 + H.h u u)) :=
      tendsto_const_nhds.add ((ct.tendsto (u,u)).comp (tv.prodMk_nhds tb))
    exact (NormedRing.inverse_continuousAt un.unit).tendsto.comp t
  have step_limit {a b : I → V} {z : I → D} {a₀ b₀ : V} {z₀ : D}
      (ta : Tendsto a l (𝓝 a₀)) (tz : Tendsto z l (𝓝 z₀)) (tb : Tendsto b l (𝓝 b₀)) :
      Tendsto (fun i => H.step (a i) (z i) (b i)) l (𝓝 (H.step a₀ z₀ b₀)) :=
    tb.sub ((((ct.tendsto (b₀,a₀)).comp (tb.prodMk_nhds ta)).mul tz).smul ta)
  have t := step_limit (tv.add tw) (coeff _ tw)
    (step_limit (tv.add tv) (coeff _ tv).star tx)
  have eq : H.step (u+u) c (H.step (u+u) (star c) y) = y :=
    (isometry (parameter hu hu (Ring.inverse_mul_cancel _ un)
      (Ring.mul_inverse_cancel _ un))).apply_symm_apply _
  rw [eq] at t
  exact t

end ACSP.Hermitian.Form
