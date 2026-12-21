import ACSP.PrimeTopology
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Identifying two completions of a field

For equivalent absolute values the two dense embeddings extend to
mutually inverse continuous maps. Powers of a single small element
give the uniform continuity in both directions.
-/
namespace ACSP.Hermitian.PrimeTopology
open Topology
noncomputable section

variable {F K T : Type} [Field F] [NormedField K] [NormedField T]
    [CompleteSpace K] [CompleteSpace T]
    (i : F →+* K) (j : F →+* T)

omit [CompleteSpace K] in
theorem extension (d : DenseRange i) (rel : ∀ x y, ‖i x‖ < ‖i y‖ → ‖j x‖ < ‖j y‖)
    (a : F) (ne : a ≠ 0) (small : ‖j a‖ < 1) :
    ∃ f : K →+* T, Continuous f ∧ ∀ x, f (i x) = j x := by
  let _ := PseudoMetricSpace.induced i inferInstance
  have ind : IsUniformInducing i := Isometry.isUniformInducing (f := i) (fun _ _ => rfl)
  have unif : UniformContinuous j := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε he
    obtain ⟨n,h⟩ := exists_pow_lt_of_lt_one he small
    refine ⟨‖i (a ^ n)‖,norm_pos_iff.mpr ((map_ne_zero_iff i i.injective).mpr
      (pow_ne_zero _ ne)),?_⟩
    intro x y g
    change dist (i x) (i y) < _ at g
    rw [dist_eq_norm,← map_sub] at g ⊢
    refine (rel _ _ g).trans ?_
    rwa [map_pow,norm_pow]
  exact ⟨IsDenseInducing.extendRingHom ind d unif,
    (uniformContinuous_uniformly_extend ind d unif).continuous,
    (ind.isDenseInducing d).extend_eq unif.continuous⟩

theorem compare (di : DenseRange i) (dj : DenseRange j)
    (rel : ∀ x y, ‖i x‖ < ‖i y‖ ↔ ‖j x‖ < ‖j y‖)
    (a : F) (ne : a ≠ 0) (small : ‖j a‖ < 1) :
    ∃ f : K ≃+* T, Continuous f ∧ Continuous f.symm ∧ ∀ x, f (i x) = j x := by
  have h : ‖i a‖ < 1 := by simpa using (rel a 1).mpr (by simpa using small)
  obtain ⟨f,cf,hf⟩ := extension i j di (fun x y => (rel x y).mp) a ne small
  obtain ⟨g,cg,hg⟩ := extension j i dj (fun x y => (rel x y).mpr) a ne h
  have left : g ∘ f = id :=
    di.equalizer (cg.comp cf) continuous_id (funext fun x => by simp [hf,hg])
  have right : f ∘ g = id :=
    dj.equalizer (cf.comp cg) continuous_id (funext fun x => by simp [hf,hg])
  exact ⟨{ f with
      invFun := g
      left_inv := fun x => congrFun left x
      right_inv := fun x => congrFun right x },cf,cg,hf⟩

section Split
open NumberField hiding place
open IsDedekindDomain Auxiliary.EmbeddingPrime
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime] (σ : E →+* ℚ_[p])

theorem small (x : E) (h : (FinitePlace.mk (place σ)).val x < 1) : ‖σ x‖ < 1 := by
  let v := place σ
  have hv : v.valuation E x < 1 := by
    change ‖algebraMap E (v.adicCompletion E) x‖ < 1 at h
    exact (v.valuedAdicCompletion_eq_valuation' x) ▸ Valued.toNormedField.norm_lt_one_iff.mp h
  obtain ⟨a,d,eq⟩ := v.exists_primeCompl_mul_eq_of_integer x hv.le
  have mem_a : a ∈ v.asIdeal := by
    rw [← FinitePlace.norm_lt_one_iff_mem E,← eq,map_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (FinitePlace.norm_le_one E v d.val)).trans_lt h
  have k := (mem σ a).mp mem_a
  rw [← eq,map_mul,norm_mul,unit σ d.val d.property,mul_one] at k
  exact k

theorem padic :
    ∃ e : (place σ).adicCompletion E ≃+* ℚ_[p], Continuous e ∧ Continuous e.symm ∧
      ∀ x, e (algebraMap E ((place σ).adicCompletion E) x) = σ x := by
  have rel : (FinitePlace.mk (place σ)).val.IsEquiv
      ((NormedField.toAbsoluteValue ℚ_[p]).comp σ.injective) :=
    AbsoluteValue.isEquiv_of_lt_one_imp (nontrivial (place σ)) (small σ)
  have d : DenseRange σ := by
    apply DenseRange.of_comp (g := fun a : ℚ => (a : E))
    simpa only [Function.comp_def,map_ratCast] using Padic.denseRange_ratCast p
  exact compare (algebraMap E ((place σ).adicCompletion E)) σ ((place σ).denseRange_algebraMap E) d (fun x y => rel.lt_iff_lt (x := x) (y := y)) (p:E)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (by rw [map_natCast]; exact Padic.norm_p_lt_one)

end Split
end
end ACSP.Hermitian.PrimeTopology
