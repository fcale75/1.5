import ACSP.LatticePivot

/-!
# One character value for all lattices

After fixing s, only two possible parameters x occur. For either of
them the determinant correction tends to the identity uniformly on
the integral trace of the rank-one matrix. Local constancy gives
exact equality of the resulting character values.
-/
namespace ACSP.Sp.Line
open Matrix Filter Topology
open scoped Matrix
noncomputable section
variable {P k : Type} [Field P] [Field k] {O : Subring P} {ψ : P → kˣ} {a b q s : P}

variable [TopologicalSpace P] [IsTopologicalRing P] [ContinuousInv₀ P] [T2Space P]
    [CompactSpace O]

theorem uniform_correction (op : (O : Set P) ∈ 𝓝 0) (lc : IsLocallyConstant ψ)
    (s x e : P) {v : ℕ → P} (lim : Tendsto v atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ c ∈ O, ∃ d ∈ O, d * (1 + v n * x * c) = 1 ∧
      ψ (s * (x * (1+d) * e)) = ψ (s * (x * 2 * e)) := by
  let U := {y : P | ∃ d ∈ O, d * (1+y) = 1 ∧
    ψ (s * (x * (1+d) * e)) = ψ (s * (x * 2 * e))}
  have near : U ∈ 𝓝 0 := by
    have one : Tendsto (fun y : P => 1+y) (𝓝 0) (𝓝 1) := by
      simpa using! (continuous_const.add continuous_id : Continuous (fun y : P => 1+y)).tendsto 0
    have inv : Tendsto (fun y : P => (1+y)⁻¹) (𝓝 0) (𝓝 1) := by
      simpa only [inv_one] using one.inv₀ one_ne_zero
    have sub : Tendsto (fun y : P => (1+y)⁻¹ - 1) (𝓝 0) (𝓝 0) := by
      simpa only [sub_self] using inv.sub_const 1
    have f : Continuous (fun d : P => s * (x * (1+d) * e)) := by fun_prop
    have eq := (lc.comp_continuous f).isOpen_fiber (ψ (s * (x * 2 * e)))
    have at1 : (ψ ∘ (fun d : P => s * (x * (1+d) * e))) 1 = ψ (s * (x * 2 * e)) := by
      simp [one_add_one_eq_two]
    filter_upwards [one.eventually_ne one_ne_zero, sub.eventually (eventually_mem_set.mpr op),
      inv.eventually (eq.eventually_mem at1)] with y hy hmem heq
    exact ⟨_,by simpa using O.add_mem hmem O.one_mem, inv_mul_cancel₀ hy,heq⟩
  have cp : IsCompact (O : Set P) := isCompact_iff_compactSpace.mpr inferInstance
  exact compact_limit (fun p : P × P => p.1 * x * p.2) (by fun_prop) (by simp) lim cp near

variable {t : ℕ} {z : P}

omit [TopologicalSpace P] [IsTopologicalRing P] [ContinuousInv₀ P] [T2Space P] [CompactSpace O] in
theorem meets_of_parameters (val : ∀ y : P, y ∈ O ∨ y⁻¹ ∈ O)
    (small : ∃ w ∈ O, q = (t:P)*w)
    (param : ∀ e, e = a ∨ e = -b → ∃ x ∈ O, ∀ c ∈ O, ∃ d ∈ O,
      d * (1 + q*x*c) = 1 ∧ ψ (s * (x * (1+d) * e)) = ψ z) :
    meets O ψ a b q s t (ψ z) := by
  intro L
  obtain ⟨M,hM,int,rank,e⟩ := both_orders val a b L
  obtain ⟨x,hx,good⟩ := param _ e
  obtain ⟨d,hd,unit,char⟩ := good _ (integral_trace hM)
  let h : SL P := ⟨1 + q • corrected x d M,corrected_det rank unit⟩
  refine ⟨h,?_,corrected x d M,corrected_integral hx hd hM,rfl,?_⟩
  · obtain ⟨w,hw,eq⟩ := small
    refine ⟨_,integral_smul hw (corrected_conjugate hx hd hM int),?_⟩
    change L.inv * (1 + q • corrected x d M) * L.val = _
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,L.inv_val,
      Matrix.smul_mul,eq,mul_smul]
  · rw [corrected_trace,char]

theorem all_lattices [NeZero (2:P)] (op : (O : Set P) ∈ 𝓝 0)
    (val : ∀ y : P, y ∈ O ∨ y⁻¹ ∈ O)
    (add : ∀ x y, ψ (x+y) = ψ x * ψ y) (lc : IsLocallyConstant ψ)
    (nt : (t:P) ≠ 0) (lt : Tendsto (fun n : ℕ => (t:P)^n) atTop (𝓝 0))
    (ha : a ≠ 0) (hb : b ≠ 0) (z : P) :
    ∃ s : P, s ≠ 0 ∧ ∀ v : ℕ → P, Tendsto v atTop (𝓝 0) →
      ∀ᶠ n in atTop, Level O ψ a b (v n) s ∧ (∃ w ∈ O, v n = (t:P)*w) ∧
        meets O ψ a b (v n) s t (ψ z) := by
  have take (e : P) : ∀ᶠ l : ℕ in atTop, (t:P)^l * (z / (2*e)) ∈ O := by
    have L : Tendsto (fun l : ℕ => (t:P)^l * (z / (2*e))) atTop (𝓝 0) := by
      simpa only [zero_mul] using lt.mul_const (z / (2*e))
    exact L.eventually (eventually_mem_set.mpr op)
  obtain ⟨l,ia,ib⟩ := ((take a).and (take (-b))).exists
  let s := ((t:P)^l)⁻¹
  let x := fun e : P => (t:P)^l * (z / (2*e))
  have unit := pow_ne_zero l nt
  have eq (e : P) (ne : e ≠ 0) : s * (x e * 2 * e) = z := by
    unfold s x
    field_simp
  refine ⟨s,inv_ne_zero unit,?_⟩
  intro v lim
  have div : Tendsto (fun n => v n / (t:P)) atTop (𝓝 0) := by
    simpa only [zero_div] using lim.div_const (t:P)
  filter_upwards [small_level add lc op a b s lim,div.eventually (eventually_mem_set.mpr op),
    uniform_correction op lc s (x a) a lim, uniform_correction op lc s (x (-b)) (-b) lim]
    with n D hn ga gb
  have small : ∃ w ∈ O, v n = (t:P)*w := ⟨_,hn,(mul_div_cancel₀ _ nt).symm⟩
  refine ⟨D,small,meets_of_parameters val small ?_⟩
  rintro e (rfl|rfl)
  · rw [eq _ ha] at ga
    exact ⟨_,ia,ga⟩
  · rw [eq _ (neg_ne_zero.mpr hb)] at gb
    exact ⟨_,ib,gb⟩

end
end ACSP.Sp.Line
