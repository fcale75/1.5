import ACSP.StrongApproximation
import ACSP.AdelicFactor
import ACSP.ReplaceFactor

/-!
# Strong approximation with one omitted place

Approximation away from p involves no coordinates at p. Passing to
the restricted product, one can delete the component at p in any chart.
-/
namespace ACSP.Arithmetic
open Topology Filter
noncomputable section
variable {ι R A : Type} [Group R] [Group A] [TopologicalSpace A] {L : LocalGroups ι}
    (ρ : R →* L.H) (T : ∀ v, Subgroup (L.G v)) (p : ι)

def StrongAway : Prop :=
  ∀ s : Set ι, s.Finite → p ∉ s → ∀ y : ∀ v, L.G v, (∀ v ∈ s, y v ∈ T v) →
    ∀ U : ∀ v, Set (L.G v), (∀ v ∈ s, U v ∈ 𝓝 (y v)) →
      ∃ g : R, (∀ v ∈ s, ρ g v ∈ U v) ∧ ∀ v ∉ s, v ≠ p → ρ g v ∈ L.K v

variable {ρ T} (w : L.Place A)

theorem StrongAway.closure (h : StrongAway ρ T w.v) (y : L.H) (hy : ∀ v, y v ∈ T v)
    (one : w.factor.proj y = 1) :
    y ∈ closure (Set.range fun g : R => w.factor.outside (ρ g)) := by
  classical
  let f := w.factor.outside.comp ρ
  let J (v : ι) : Subgroup (L.G v) := if v = w.v then ⊥ else T v
  have zero (g : R) : f g w.v = 1 := by
    change (L.factor w.v).proj (ρ g * ((L.factor w.v).incl
      (w.chart (w.chart.symm (ρ g w.v))))⁻¹) = 1
    rw [map_mul,map_inv,(L.factor w.v).left,ContinuousMulEquiv.apply_symm_apply]
    exact mul_inv_cancel _
  have other (g : R) (v : ι) (ne : v ≠ w.v) : f g v = ρ g v := by
    change (L.factor v).proj (ρ g * ((L.factor w.v).incl
      (w.chart (w.chart.symm (ρ g w.v))))⁻¹) = _
    rw [map_mul,map_inv,L.disjoint ne,inv_one,mul_one]
    rfl
  have approx : StrongApproximation f ⊤ J := by
    intro s fin z hz U near
    let s' := s \ {w.v}
    obtain ⟨g,hit,int⟩ := h s' fin.sdiff (fun a => a.2 rfl) z (by
      intro v hv
      have e : v ≠ w.v := hv.2
      simpa [J,e] using hz v hv.1) U (fun v hv => near v hv.1)
    refine ⟨g,Subgroup.mem_top _,?_,?_⟩
    · intro v hv
      by_cases e : v = w.v
      · subst v
        have eq : z w.v = 1 := by simpa [J] using hz w.v hv
        rw [zero,← eq]
        exact mem_of_mem_nhds (near _ hv)
      rw [other _ _ e]
      exact hit _ ⟨hv,e⟩
    intro v hv
    by_cases e : v = w.v
    · subst v
      rw [zero]
      exact (L.K _).one_mem
    rw [other _ _ e]
    exact int v (fun a => hv a.1) e
  have mem := approx.closure y (by
    intro v
    by_cases e : v = w.v
    · subst v
      change w.chart.symm (y w.v) = 1 at one
      have eq := (map_eq_one_iff _ w.chart.symm.injective).mp one
      simp [J,eq]
    simpa [J,e] using hy v)
  rw [adelic,Subgroup.map_top] at mem
  exact mem

end
end ACSP.Arithmetic
