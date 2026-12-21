import ACSP.ComponentSurjection
import ACSP.QuotientLimit
import ACSP.NegativeLines

/-! # All singular classes on the ball quotient come from the labels -/
namespace ACSP.Picard.Singular
open scoped unitInterval
noncomputable section
variable {A D k : Type} [Field k] [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace D] [ContractibleSpace D]

theorem integrate_copies (w : cocycles (A × D) k) :
    ∃ u : A × D → k, ∀ p : C(I,A × D), w.val p = u (p 1) - u (p 0) := by
  let j (a : A) : C(D,A × D) := ⟨fun x => (a,x),by fun_prop⟩
  choose v hv using fun a => integrate_contraction (pull (j a) k w)
  refine ⟨fun x => v x.1 x.2,fun p => ?_⟩
  let r : C(I,D) := ⟨fun i => (p i).2,by fun_prop⟩
  have lc : IsLocallyConstant (fun i => (p i).1) :=
    (IsLocallyConstant.iff_continuous _).mpr (continuous_fst.comp p.continuous)
  have const (i) : (p i).1 = (p 0).1 := lc.apply_eq_of_preconnectedSpace i 0
  have eq : (j (p 0).1).comp r = p := ContinuousMap.ext fun i =>
    Prod.ext (const i).symm rfl
  have h := hv (p 0).1 r
  change w.val ((j (p 0).1).comp r) = _ at h
  rw [eq] at h
  dsimp only
  rw [const 1]
  exact h

end
end ACSP.Picard.Singular

namespace ACSP.Picard.Sim.Ball
open Singular Labels
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {X k : Type} [MulAction Γ X] [Field k] {q : ℕ} [Finite I]
local notation "G" => GroupAt ℚ_[t] I

theorem Labels.read_surjective : Function.Surjective (readLevel τ X k q) := by
  intro c
  let f (a : Γ × X) (g : G) := c.val a.1 (atPoint τ q a.2 g)
  have fix (u : G) (hu : u ∈ fullLevel t I q) : translate _ G k u f = f := by
    funext a g
    exact congrArg (fun y => c.val a.1 ⟨a.2,y⟩) (QuotientGroup.mk_mul_of_mem g hu)
  have sm : f ∈ functions (Γ × X) G k :=
    smooth_of_fixed (μ := translate _ G k) (v := f) (U := fullLevel t I q) (full_open q) fix
  have hc : (⟨f,sm⟩ : functions (Γ × X) G k) ∈ cycles τ X k :=
    fun g h x y => c.property g h (atPoint τ q x y)
  let z : atLevel τ X k q := ⟨⟨_,hc⟩,fun u hu => Subtype.ext (Subtype.ext (fix u hu))⟩
  refine ⟨z,Subtype.ext ?_⟩
  funext g b
  obtain ⟨x,y,rfl⟩ := every b
  exact fromLevel_point z g x y

theorem negative_contractible : ContractibleSpace NegativeLines.Line :=
  NegativeLines.star_convex.contractibleSpace ⟨_,NegativeLines.center_mem⟩

namespace Copies
variable {D : Type} [TopologicalSpace D] [ContractibleSpace D] [T2Space D]
    [LocallyCompactSpace D] [MulAction Γ D] [ContinuousConstSMul Γ D]
    [ProperlyDiscontinuousSMul Γ (Copies τ X D q)] [IsCancelSMul Γ (Copies τ X D q)]

theorem singular_surjective :
    Function.Surjective (singularClass (space (τ := τ) (X := X) (D := D) (q := q)).cover k) := by
  let L := (space (τ := τ) (X := X) (D := D) (q := q)).cover
  let f : C(Copies τ X D q,Base τ X D q) := ⟨L.p,L.quotient.toIsQuotientMap.continuous⟩
  intro y
  obtain ⟨w,rfl⟩ := (Singular.boundary (Base τ X D q) k).range.mkQ_surjective y
  obtain ⟨u,hu⟩ := integrate_copies (pull f k w)
  obtain ⟨c,hc⟩ := L.class_of_primitive w u hu
  obtain ⟨z,rfl⟩ := Labels.read_surjective c
  exact ⟨z,hc⟩

set_option maxHeartbeats 900000 in
theorem fixed_equivalence (M : Model τ X k) (tk : (t:k) ≠ 0) :
    ∃ e : fullFixed q M.ρ ≃ₗ[k] H1 (Base τ X D q) k,
      ∀ c, e (toClass M q c) = singularClass (space (τ := τ) (X := X) (q := q) (D := D)).cover k c := by
  obtain ⟨j,inj,h⟩ := comparison M tk (space (τ := τ) (X := X) (q := q) (D := D)).cover
  refine ⟨LinearEquiv.ofBijective j ⟨inj,?_⟩,h⟩
  intro y
  obtain ⟨c,rfl⟩ := singular_surjective (τ := τ) (X := X) (k := k) (D := D) (q := q) y
  exact ⟨_,h c⟩

end Copies
end
end ACSP.Picard.Sim.Ball
