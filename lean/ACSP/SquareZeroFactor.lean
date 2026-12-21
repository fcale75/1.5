import ACSP.SquareZeroChart

/-! # Reading a point near the identity in affine coordinates -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k A R : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (I : Ideal A)
set_option maxHeartbeats 1800000
variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

variable (j : base k R ⟶ G) [IsOpenImmersion j.left]
    (incl : Set.range (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G).left ⊆ Set.range j.left)

omit [GrpObj G] in
theorem cancel_chart {x y : R →ₐ[k] A} (h : change x ≫ j = change y ≫ j) : x = y := by
  apply (pointEquiv (R := k) (A := R) (B := A)).injective
  change change x = change y
  ext1
  apply (cancel_mono j.left).mp
  exact congrArg Over.Hom.left h

include incl in
theorem factor_identity {B : Type} [CommRing B] [Algebra k B]
    (r : A →ₐ[k] B) (onto : Function.Surjective (change r).left)
    (x : base k A ⟶ G) (hx : change r ≫ x = 1) :
    ∃ a : R →ₐ[k] A, change a ≫ j = x := by
  let t : base k B ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk (base k B).hom (Category.comp_id _)
  have eq : (change r).left ≫ x.left = t.left ≫ (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G).left := by
    rw [← Over.comp_left,← Over.comp_left,hx,comp_one]
  have sub : Set.range x.left ⊆ Set.range j.left := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨s,rfl⟩ := onto z
    apply incl
    exact ⟨t.left s,congrArg (fun a : (base k B).left ⟶ G.left => a s) eq.symm⟩
  let d : base k A ⟶ base k R := Over.homMk (IsOpenImmersion.lift j.left x.left sub)
    (by rw [← Over.w j,← Category.assoc,IsOpenImmersion.lift_fac,Over.w x])
  obtain ⟨a,ha⟩ := (pointEquiv (R := k) (A := R) (B := A)).surjective d
  change change a = d at ha
  refine ⟨a,?_⟩
  rw [ha]
  ext1
  exact IsOpenImmersion.lift_fac j.left x.left sub

include incl in
theorem triple_ext (sq : I^2 = ⊥) (x y : base k (triples k I) ⟶ G)
    (zero : change (proj k I 1) ≫ x = 1)
    (eq : ∀ i, change (proj k I i) ≫ x = change (proj k I i) ≫ y) : x = y := by
  have onto := onto_spec (proj k I 1) (proj_surjective k I 1)
    (fun _ => square_kernel I sq)
  obtain ⟨a,rfl⟩ := factor_identity j incl _ onto x zero
  obtain ⟨b,rfl⟩ := factor_identity j incl _ onto y ((eq 1).symm.trans zero)
  have e : a = b := by
    apply AlgHom.ext
    intro z
    apply Subtype.ext
    funext i
    have h := eq i
    rw [← Category.assoc,← Category.assoc,← change_comp,← change_comp] at h
    exact DFunLike.congr_fun (cancel_chart j h) z
  rw [e]

end
end ACSP.Inversion.SquareZero
