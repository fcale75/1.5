import ACSP.InversionIntersections

/-! # Shrinking a common affine neighborhood of two points -/
namespace ACSP.Inversion.ProjectivePair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
noncomputable section
variable {X : Scheme.{0}}

/-- The only neighborhood condition needed for an invariant affine cover. -/
def commonAffine (X : Scheme.{0}) : Prop :=
  ∀ x y : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ y ∈ U

theorem basic_add_mem {U : X.Opens} {f g : Γ(X,U)} {x : X}
    (hf : x ∈ X.basicOpen f) (hg : x ∉ X.basicOpen g) :
    x ∈ X.basicOpen (f+g) := by
  have hx := X.basicOpen_le f hf
  rw [X.mem_basicOpen f x hx] at hf
  rw [X.mem_basicOpen g x hx] at hg
  rw [X.mem_basicOpen _ x hx,map_add]
  let p := (X.presheaf.germ U x hx).hom
  have h : IsUnit (p f + p g + -p g) := by rw [add_neg_cancel_right]; exact hf
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h).resolve_right
    (fun neg => hg (by simpa using neg.neg))

theorem commonAffine.shrink (h : commonAffine X) {x y : X} {V : X.Opens}
    (hx : x ∈ V) (hy : y ∈ V) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ y ∈ W ∧ W ≤ V := by
  obtain ⟨U,aff,xu,yu⟩ := h x y
  obtain ⟨f,lf,xf⟩ := aff.exists_basicOpen_le ⟨x,hx⟩ xu
  obtain ⟨g,lg,yg⟩ := aff.exists_basicOpen_le ⟨y,hy⟩ yu
  by_cases yf : y ∈ X.basicOpen f
  · exact ⟨_,aff.basicOpen f,xf,yf,lf⟩
  by_cases xg : x ∈ X.basicOpen g
  · exact ⟨_,aff.basicOpen g,xg,yg,lg⟩
  exact ⟨_,aff.basicOpen (f+g),basic_add_mem xf xg,add_comm g f ▸ basic_add_mem yg yf,
    (X.basicOpen_add_le f g).trans (sup_le lf lg)⟩

theorem commonAffine.pullback {Y : Scheme.{0}} (h : commonAffine Y) (f : X ⟶ Y)
    [IsAffineHom f] : commonAffine X := by
  intro x y
  obtain ⟨V,a,hx,hy⟩ := h (f x) (f y)
  exact ⟨f ⁻¹ᵁ V,a.preimage f,hx,hy⟩

end
end ACSP.Inversion.ProjectivePair
