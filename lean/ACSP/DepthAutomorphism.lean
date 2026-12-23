import ACSP.DepthLatticeCounts
import ACSP.ArithmeticFunctor

/-! # Rational conjugation acts on the arithmetic completion

An automorphism need not fix the initial compact open. The image
of that compact open has compact preimage, which suffices.
-/
namespace ACSP.Sp.Parameter.Depth
open Kernel Levels Arithmetic
noncomputable section
variable {S G k : Type} [Group S] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G} {W : Subgroup G}
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {t : P}
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
namespace Tower
variable (D : Tower δ U I O)
local notation "Π" => Arithmetic.p δ U
local notation "E₀" => GroupOf δ U
variable [T2Space G] [TotallyDisconnectedSpace G]
    (α : S ≃* S) (β : G ≃ₜ* G) (square : ∀ x, δ (α x) = β (δ x))

include D square in
theorem lift_map :
    ∃ f : (E₀) →* (E₀), Continuous f ∧
      (∀ x, f (j δ U x) = j δ U (α x)) ∧ ∀ y, (Π) (f y) = β ((Π) y) := by
  let W := U.toSubgroup.map β.toMonoidHom
  have cp : IsCompact (W : Set G) := D.compact.image β.continuous
  let d := (j δ U).comp α.toMonoidHom
  have sub (x : Arithmetic.lattice δ U) : d x.val ∈ W.comap (Π) :=
    ⟨δ x.val,x.property,(square x.val).symm⟩
  obtain ⟨f,c,h⟩ := extend_lattice δ U D.compact d (W.comap (Π))
    ((properties δ U D.compact D.dense).2.2.isCompact_preimage cp) sub
  refine ⟨f,c,h,fun y => ?_⟩
  have a : Continuous ((Π) ∘ f) := (projection_continuous _ _).comp c
  have b : Continuous (β ∘ (Π)) := β.continuous.comp (projection_continuous _ _)
  refine congrFun ((rational_dense δ (cosetAction δ U)).equalizer a b ?_) y
  funext x
  change (Π) (f (j δ U x)) = β (δ x)
  rw [h]
  exact square x

include D square in
theorem lift_auto :
    ∃ e : (E₀) ≃ₜ* (E₀), ∀ y, (Π) (e y) = β ((Π) y) := by
  have inv (x : S) : δ (α.symm x) = β.symm (δ x) := by
    rw [← β.symm_apply_apply (δ (α.symm x)),← square,α.apply_symm_apply]
  obtain ⟨f,cf,hf,h⟩ := D.lift_map α β square
  obtain ⟨g,cg,hg,_⟩ := D.lift_map α.symm β.symm inv
  have l : Function.LeftInverse g f := by
    intro x
    refine (rational_dense δ (cosetAction δ U)).induction_on x
      (isClosed_eq (cg.comp cf) continuous_id) ?_
    intro s
    change g (f (j δ U s)) = j δ U s
    rw [hf,hg,α.symm_apply_apply]
  have r : Function.RightInverse g f := by
    intro x
    refine (rational_dense δ (cosetAction δ U)).induction_on x
      (isClosed_eq (cf.comp cg) continuous_id) ?_
    intro s
    change f (g (j δ U s)) = j δ U s
    rw [hg,hf,α.apply_symm_apply]
  exact ⟨{ toFun := f, invFun := g, left_inv := l, right_inv := r, map_mul' := map_mul f,
           continuous_toFun := cf, continuous_invFun := cg },h⟩

end Tower
end
end ACSP.Sp.Parameter.Depth
