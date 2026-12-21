import ACSP.WeightLaurent

/-! # Collecting the powers of a scalar in a vector valued Laurent polynomial -/
namespace ACSP.Detection.WeightGroups
open Polynomial Filter Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]


def Expansion (f : Kˣ → V) : Prop :=
  ∃ s : Finset ℤ, ∀ t : Finset ℤ, s ⊆ t → ∃ c : ℤ → V,
    ∀ u : Kˣ, f u = ∑ i ∈ t, (u:K)^i • c i

namespace Expansion
variable {f g : Kˣ → V}

theorem term (i : ℤ) (x : V) : Expansion (fun u : Kˣ => (u:K)^i • x) := by
  refine ⟨{i},fun t h => ⟨fun j => if j = i then x else 0,?_⟩⟩
  have hi : i ∈ t := h (Finset.mem_singleton_self i)
  intro u
  simp [smul_ite,hi]

theorem add (h : Expansion f) (k : Expansion g) : Expansion (fun u => f u + g u) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨r,hr⟩ := k
  refine ⟨s ∪ r,fun t ht => ?_⟩
  obtain ⟨c,hc⟩ := hs t (Finset.subset_union_left.trans ht)
  obtain ⟨d,hd⟩ := hr t (Finset.subset_union_right.trans ht)
  refine ⟨fun i => c i + d i,fun u => ?_⟩
  simp only [hc,hd,smul_add,Finset.sum_add_distrib]

theorem sum {I : Type} (s : Finset I) (f : I → Kˣ → V) (h : ∀ i, Expansion (f i)) :
    Expansion (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using term (K := K) 0 (0:V)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem linear {W : Type} [AddCommGroup W] [Module K W] (h : Expansion f) (L : V →ₗ[K] W) :
    Expansion (fun u => L (f u)) := by
  obtain ⟨s,hs⟩ := h
  refine ⟨s,fun t ht => ?_⟩
  obtain ⟨c,hc⟩ := hs t ht
  exact ⟨fun i => L (c i),fun u => by simp only [hc,map_sum,map_smul]⟩

theorem of_regular {a : Kˣ → K} (h : a ∈ regular K) (v : V) :
    Expansion (fun u => a u • v) := by
  obtain ⟨n,p,e⟩ := h
  have eq (u : Kˣ) : a u • v =
      ∑ i ∈ Finset.range (p.natDegree+1), (u:K)^((i:ℤ)-n) • (p.coeff i • v) := by
    have ne := pow_ne_zero n u.ne_zero
    rw [← inv_mul_cancel_left₀ ne (a u),e,eval_eq_sum_range,Finset.mul_sum,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [zpow_sub₀ u.ne_zero,zpow_natCast,zpow_natCast,smul_smul]
    congr 1
    ring
  simp_rw [eq]
  exact sum _ _ fun i => term _ _

end Expansion

end
end ACSP.Detection.WeightGroups
