import ACSP.ScalarSupport
import ACSP.StrongApproximation

/-!
# Isolating the component of a rational one-parameter family

The parameter must vary continuously for each local topology, and
integral parameters must give integral elements at almost every prime.
-/
namespace ACSP.Arithmetic
open Topology NumberField IsDedekindDomain Filter Hermitian RestrictedProduct
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem single_component (f : F → M.H) (zero : f 0 = 1)
    (ct : ∀ (w : Pl) (a : F), Tendsto (fun b => f b w)
      (comap (algebraMap F (w.adicCompletion F)) (𝓝 (algebraMap F (w.adicCompletion F) a)))
      (𝓝 (f a w)))
    (good : ∀ᶠ w : Pl in cofinite, ∀ a : F, algebraMap F (w.adicCompletion F) a ∈
      w.adicCompletionIntegers F → f a w ∈ M.K w) (v : Pl) :
    (M.factor v).incl (f 1 v) ∈ closure (Set.range f) := by
  classical
  let y := (M.factor v).incl (f 1 v)
  let D := {w : Pl | (∀ a : F, algebraMap F (w.adicCompletion F) a ∈
    w.adicCompletionIntegers F → f a w ∈ M.K w) ∧ w ≠ v}
  have big : cofinite ≤ 𝓟 D := le_principal_iff.mpr
    (inter_mem good (Set.finite_singleton v).compl_mem_cofinite)
  let a : RestrictedProduct M.G (fun i => (M.K i : Set (M.G i))) (𝓟 D) :=
    RestrictedProduct.mk y (eventually_principal.mpr fun w hw => by
      change (M.factor w).proj ((M.factor v).incl (f 1 v)) ∈ M.K w
      rw [M.disjoint hw.2]
      exact (M.K w).one_mem)
  apply mem_closure_iff_nhds.mpr
  intro W hW
  have hw : inclusion M.G _ big ⁻¹' W ∈ 𝓝 a :=
    (continuous_inclusion big).continuousAt (x := a) hW
  rw [isEmbedding_coe_of_principal.nhds_eq_comap,mem_comap] at hw
  obtain ⟨V,hV,sub⟩ := hw
  rw [nhds_pi,Filter.mem_pi] at hV
  obtain ⟨s,fin,U,near,small⟩ := hV
  let e (w : Pl) : F := if w = v then 1 else 0
  have eq (w : Pl) : f (e w) w = a w := by
    change f (e w) w = (M.factor w).proj ((M.factor v).incl (f 1 v))
    by_cases h : w = v
    · subst w
      simp [e,(M.factor v).left]
    rw [M.disjoint h,show e w = 0 by simp [e,h],zero]
    rfl
  have pick (w : Pl) : ∃ O ∈ 𝓝 (algebraMap F (w.adicCompletion F) (e w)),
      ∀ b : F, algebraMap F (w.adicCompletion F) b ∈ O → f b w ∈ U w := by
    have n := near w
    rw [← eq] at n
    exact mem_comap.mp (ct w (e w) n)
  choose O nearO hits using pick
  obtain ⟨b,hb,away,int⟩ := SplitApprox.supported v s fin O
    (by simpa [e] using nearO v) (fun w _ ne => by simpa [e,ne] using nearO w)
  let c : RestrictedProduct M.G (fun i => (M.K i : Set (M.G i))) (𝓟 D) :=
    RestrictedProduct.mk (f b) (eventually_principal.mpr fun w hw => hw.1 _ (int w hw.2))
  refine ⟨f b,sub (a := c) (small ?_),b,rfl⟩
  intro w sw
  by_cases h : w = v
  · subst w
    exact hits v b hb
  exact hits w b (away w sw h)

end
end ACSP.Arithmetic
