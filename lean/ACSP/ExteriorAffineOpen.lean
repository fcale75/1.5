import ACSP.AffineProductChart

/-! # The product open is affine -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj

noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {X P T U : Over (Spec (CommRingCat.of k))}

variable {J : Type} [Fintype J] (p : J → (P ⟶ X))
    (lim : IsLimit (Fan.mk (f := fun _ : J => X) P p)) (V : J → X.left.Opens)

theorem mem_box (x : P.left) :
    x ∈ (⨅ i, (p i).left ⁻¹ᵁ V i) ↔ ∀ i, (p i).left x ∈ V i := by
  change x ∈ ((⨅ i, (p i).left ⁻¹ᵁ V i : P.left.Opens) : Set P.left) ↔ _
  rw [TopologicalSpace.Opens.coe_iInf,Set.mem_iInter]
  rfl

include lim in
theorem affine_box (h : ∀ i, IsAffineOpen (V i)) :
    IsAffineOpen (⨅ i, (p i).left ⁻¹ᵁ V i) := by
  let W := ⨅ i, (p i).left ⁻¹ᵁ V i
  have proj (i : J) := into_chart (V i) (inc P W ≫ p i)
    (fun x => (mem_box p V _).mp x.property i)
  choose q hq using proj
  let F := fun i => chart X (V i)
  let c : Fan F := Fan.mk (chart P W) q
  suffices Nonempty (IsLimit c) from affine_over F h c this.some
  let l (s : Fan F) := Fan.IsLimit.lift lim (fun i => s.proj i ≫ inc X (V i))
  have fac (s : Fan F) (i : J) : l s ≫ p i = s.proj i ≫ inc X (V i) :=
    Fan.IsLimit.fac lim _ _
  have lifts (s : Fan F) : ∃ g : s.pt ⟶ chart P W, g ≫ inc P W = l s := by
    apply into_chart
    intro x
    apply (mem_box p V _).mpr
    intro i
    change (l s ≫ p i).left x ∈ V i
    rw [fac]
    exact ((s.proj i).left x).property
  choose g hg using lifts
  refine ⟨Fan.IsLimit.mk c g ?_ ?_⟩
  · intro s i
    change g s ≫ q i = s.proj i
    apply inc_cancel (V i)
    rw [Category.assoc,hq,← Category.assoc,hg,fac]
  intro s f hf
  apply inc_cancel W
  rw [hg]
  apply Fan.IsLimit.hom_ext lim
  intro i
  change (f ≫ inc P W) ≫ p i = l s ≫ p i
  rw [fac,Category.assoc,← hq,← Category.assoc,show f ≫ q i = s.proj i from hf i]

end
end ACSP.Polarization
