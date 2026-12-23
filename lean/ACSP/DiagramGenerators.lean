import ACSP.DiagramEvaluationChart

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable [Fintype ι] {G : Type} {r : ℕ}

namespace Twist

variable {M : Finset ι → Submodule k V} (t : Action ι k V) (i : G → ι) (v : G → V)

theorem common_power [Finite G] (h : t.Coherent M) (hv : ∀ g, v g ∈ M {i g}) :
    ∃ r : ℕ, 0 < r ∧ ∀ j g, t.move (r • step j (i g)) (v g) ∈ M {j} := by
  let := Fintype.ofFinite G
  choose n hn using fun z : ι × G => h.extend (i z.2) z.1 (hv z.2)
  refine ⟨Finset.univ.sup n + 1,by omega,fun j g =>
    hn (j,g) _ (le_trans ?_ (Nat.le_succ _))⟩
  exact Finset.le_sup (f := n) (Finset.mem_univ _)

theorem generators (h : t.Coherent M) :
    ∃ (B : Type) (_ : Finite B) (b : B → ι) (w : B → V),
      (∀ g, w g ∈ M {b g}) ∧
      ∀ j, ∀ N : Submodule k V, Operators.invariantSpace (t.chart j) N →
        (∀ g, b g = j → w g ∈ N) → M {j} ≤ N := by
  have hh := h.finite
  unfold Action.ChartFinite Operators.generated at hh
  choose s hs gen using hh
  refine ⟨Σ j, ↥(s j),inferInstance,fun z => z.1,fun z => z.2.val,
    fun z => hs _ _ z.2.property,fun j N stableN m => ?_⟩
  exact gen j N stableN (fun x hx => m ⟨j,⟨x,hx⟩⟩ rfl)

end Twist

def HasCharts (M : Finset ι → Submodule k V) : Prop :=
  ∃ t : Action ι k V, t.Coherent M

theorem resolution (o : ι) : Resolvable (HasCharts (k := k) (ι := ι)) := by
  intro U ug um M h
  obtain ⟨t,coh⟩ := h
  obtain ⟨B,bf,b,w,mem,gen⟩ := Twist.generators t coh
  obtain ⟨r,hr,ext⟩ := Twist.common_power t b w coh mem
  have a := Twist.coherent (k := k) (G := B) (r := r) o
  have e := Twist.equivariant t b w (r := r) o
  exact ⟨r,hr,B,bf,Twist.evaluate t b w r,
    a.surject coh e (Twist.evaluation_onto t b w coh ext gen),
    _,a.fiber_coherent e⟩

theorem Action.Coherent.finite_cech [CharP k 2] [Nonempty ι] {t : Action ι k V}
    (h : t.Coherent M) (n : ℕ) : small M n :=
  finite_of_resolution (resolution (Classical.arbitrary ι)) M ⟨t,h⟩ n

end Diagram
end
end ACSP.Polarization.Finiteness
