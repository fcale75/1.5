import ACSP.EulerUpperInjection
import ACSP.EulerProductMap
namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y : Scheme.{0}} {M N L : X.Modules} {U : X.Opens}

variable {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) {f : Y ⟶ X}
variable {G : Type} [Group G] [Fintype G]
open Module
variable [DecidableEq G] [IsFinite f] [Etale f] [Surjective f] [AlgebraicGeometry.IsIntegral Y]
    (D : Translations f G) (n : locallyFreeOne N) (l : locallyFreeOne L)
    {u : Γ(N,U)} {w : Γ(L,U)} (hu : FrameOn N U u) (hw : FrameOn L U w)
    (ne : (f ⁻¹ᵁ U : Set Y).Nonempty) (b : G → Γ(Y,f ⁻¹ᵁ U))
    (det : (Matrix.of fun g i => deckRing (D.over g) U (b i)).det ≠ 0)
    [Module.Finite k (Sections p N ⊤)] [Module.Finite k (Sections p L ⊤)]
    [Module.Finite k (Sections p (directImage L f) ⊤)]

include ne det n l in
theorem deck_bounds (A : G → Sections p (directImage N f) ⊤ →ₗ[k] Sections p (directImage L f) ⊤)
    (prod : ∀ i t, coord (pull_generator f hw) (A i t) =
      b i * coord (pull_generator f hu) t) :
    Fintype.card G * finrank k (Sections p N ⊤) ≤ finrank k (Sections p (directImage L f) ⊤) ∧
    finrank k (Sections p (directImage N f) ⊤) ≤ Fintype.card G * finrank k (Sections p L ⊤) := by
  have : IsDomain Γ(Y,f ⁻¹ᵁ U) :=
    @AlgebraicGeometry.IsIntegral.component_integral Y _ _ ne.to_subtype
  let c : (Sections p (directImage N f) ⊤) →+ Γ(Y,f ⁻¹ᵁ U) := coord (pull_generator f hu)
  let d : (Sections p (directImage L f) ⊤) →+ Γ(Y,f ⁻¹ᵁ U) := coord (pull_generator f hw)
  have ci : Function.Injective c := by
    apply coord_inj _ _ ne
    intro y
    obtain ⟨V,hy,e,fr⟩ := n (f y)
    exact ⟨f ⁻¹ᵁ V,hy,_,inverseImage_frame f fr⟩
  let I := D.invariants p n
  let J := D.invariants p l
  constructor
  · refine lower_injection (fun g => deckRing (D.over g) U) b det c d A ci prod
      (onSections p I.pull ⊤) (I.inj ⊤) ?_
    intro g s
    have fix : (deckAct (D.over g) N).app ⊤ (onSections p I.pull ⊤ s) =
        onSections p I.pull ⊤ s :=
      congrArg (fun u : N ⟶ directImage N f => u.app ⊤ s) (I.fixed g)
    exact (deck_coord (D.over g) hu (onSections p I.pull ⊤ s)).symm.trans (congrArg c fix)
  · exact upper_injection (fun g => deckRing (D.over g) U) b det c d A ci prod
      (deck_one D.one (D.over 1)) (onSections p J.pull ⊤) (J.inj ⊤)
      (fun g => onSections p (J.act g) ⊤) (fun g => deck_coord (D.over g) hw)
      (trace_descends p J)

end
end ACSP.Polarization.Euler
