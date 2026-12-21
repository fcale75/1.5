import ACSP.DeckEtale
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Checking transitivity of translations over the ground field -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    {f : Y ⟶ X}
local notation "S" => Spec (CommRingCat.of k)

theorem open_cover_from_sections {G : Type} (d : G → (Y ⟶ X)) [∀ g, IsOpenImmersion (d g)]
    (h : ∀ a : S ⟶ X, a ≫ p = 𝟙 S → ∃ g b, b ≫ d g = a)
    {K : Type} [Field K] (a : Spec (CommRingCat.of K) ⟶ X) :
    ∃ g b, b ≫ d g = a := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  let V := ⋃ g, Set.range (d g)
  have op : IsOpen V := isOpen_iUnion fun g => IsOpenImmersion.isOpen_range (d g)
  let t := IsLocalRing.closedPoint K
  have mem : a t ∈ V := by
    by_contra bad
    obtain ⟨x,no,hx⟩ := nonempty_inter_closedPoints
      (show (Vᶜ).Nonempty from ⟨_,bad⟩) op.isClosed_compl.isLocallyClosed
    obtain ⟨g,b,e⟩ := h (pointOfClosedPoint p x hx) (pointOfClosedPoint_comp p x hx)
    apply no
    refine Set.mem_iUnion.mpr ⟨g,b (IsLocalRing.closedPoint k),?_⟩
    exact (congrArg (fun w : S ⟶ X => w (IsLocalRing.closedPoint k)) e).trans
      (pointOfClosedPoint_apply p x hx _)
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp mem
  have sub : Set.range a ⊆ Set.range (d g) := by
    rintro _ ⟨s,rfl⟩
    rwa [Subsingleton.elim s t]
  exact ⟨g,_,IsOpenImmersion.lift_fac (d g) a sub⟩

include p in
theorem geometric_transitivity [Etale f] {G : Type} (d : G → (Y ⟶ Y))
    (over : ∀ g, d g ≫ f = f)
    (h : ∀ x y : S ⟶ Y, x ≫ f ≫ p = 𝟙 S → x ≫ f = y ≫ f → ∃ g, x ≫ d g = y)
    {K : Type} [Field K] (x y : Spec (CommRingCat.of K) ⟶ Y)
    (same : x ≫ f = y ≫ f) : ∃ g, x ≫ d g = y := by
  let D (g : G) := pullback.lift (𝟙 Y) (d g) (by rw [Category.id_comp,over g] : 𝟙 Y ≫ f = d g ≫ f)
  have fst (g : G) : D g ≫ pullback.fst f f = 𝟙 Y := pullback.lift_fst _ _ _
  have snd (g : G) : D g ≫ pullback.snd f f = d g := pullback.lift_snd _ _ _
  have : ∀ g, IsOpenImmersion (D g) := fun g => etale_section (fst g)
  have cover (a : S ⟶ pullback f f) (ha : a ≫ pullback.fst f f ≫ f ≫ p = 𝟙 S) :
      ∃ g b, b ≫ D g = a := by
    obtain ⟨g,hg⟩ := h (a ≫ pullback.fst f f) (a ≫ pullback.snd f f)
      (by rwa [Category.assoc]) (by simp only [Category.assoc,pullback.condition])
    refine ⟨g,a ≫ pullback.fst f f,pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc,fst,Category.comp_id]
    · rw [Category.assoc,snd,hg]
  obtain ⟨g,b,e⟩ := open_cover_from_sections (pullback.fst f f ≫ f ≫ p) D cover
    (pullback.lift x y same)
  have eq : b = x := by
    simpa only [Category.assoc,fst,Category.comp_id,pullback.lift_fst] using
      congrArg (fun a => a ≫ pullback.fst f f) e
  refine ⟨g,?_⟩
  simpa only [Category.assoc,snd,eq,pullback.lift_snd] using
    congrArg (fun a => a ≫ pullback.snd f f) e

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
