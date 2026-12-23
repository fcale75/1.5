import ACSP.DualInvariantRange
import ACSP.PowerDegreeLaws

/-! # Identifying two descriptions of the dual by their Picard images -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
variable {A U V : Type} [AddCommGroup A] [AddCommGroup U] [AddCommGroup V]
    (f : U →+ A) (g : V →+ A)

theorem identify_images (hf : Function.Injective f) (hg : Function.Injective g)
    (same : ∀ a, a ∈ f.range ↔ a ∈ g.range) :
    ∃ e : U ≃+ V, ∀ x, g (e x) = f x := by
  have h (x : U) : ∃ y, g y = f x := (same _).mp ⟨x,rfl⟩
  choose e he using h
  have bij : Function.Bijective e := by
    refine ⟨fun x y eq => hf ((he x).symm.trans ((congrArg g eq).trans (he y))),?_⟩
    intro y
    obtain ⟨x,hx⟩ := (same (g y)).mpr ⟨y,rfl⟩
    exact ⟨x,hg ((he x).trans hx)⟩
  let a := AddMonoidHom.mk' e (fun x y => hg (by rw [he,map_add,map_add,he,he]))
  exact ⟨AddEquiv.ofBijective a bij,he⟩

variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    (v : Multiplicative V ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    {products : PicardProducts X} {E : A → X.left.Modules}
    (e : U ≃+ V) (compat : ∀ x, g (e x) = f x)

include compat in
theorem closedDual.relabel (d : closedDual v g products E) :
    closedDual ((AddEquiv.toMultiplicative e).trans v) f products E := by
  obtain ⟨j,c,h⟩ := d
  refine ⟨j,c,?_⟩
  intro x
  rw [← compat]
  exact h (e x)

end
end ACSP.Arithmetic.HamiltonSplit

namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
variable {k J I A C V : Type} [Field k] [CharP k 2] [Fintype I] [DecidableEq I]
    [DecidableEq J] [AddCommGroup A] [AddCommGroup C] [AddCommGroup V]
    {E Z Y L : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Z] [GrpObj Y] [GrpObj L]
    {c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} {O : OriginClass c R}
    {w : Omega k} (p : J → (L ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) L p))
    (e : J ≃ I)
set_option maxHeartbeats 3900000
attribute [local instance] RepresentedIndex.b EllipticIndex.ringR EllipticIndex.groupPic

attribute [local instance] PowerDegrees.hom
variable {p prod e} {H : EllipticIndex O w (fun i : I => CurveMap.axis p prod (e.symm i)) Z}
    {P : PicardSystem Z.left A} {embed : V →+ A}
    {v : Multiplicative V ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)}
    (D : PowerDegrees p prod e H P embed v)
    {U : Type} [AddCommGroup U] (f : U →+ A)
    (r : U ≃+ V) (compat : ∀ x, embed (r x) = f x)

def PowerDegrees.relabel (D : PowerDegrees p prod e H P embed v) (compat : ∀ x, embed (r x) = f x) :
    PowerDegrees p prod e H P f ((AddEquiv.toMultiplicative r).trans v) where
  degree := D.degree
  length := D.length
  middle := D.middle
  power := D.power
  back := D.back
  pre := D.pre
  post := D.post
  dual_degree := by
    intro a ha fin et sur b hb pull
    apply D.dual_degree a ha fin et sur b hb
    intro i y
    obtain ⟨x,rfl⟩ := r.surjective y
    rw [compat]
    exact pull i x
  endo := D.endo
  hom := D.hom
  entries := D.entries
  agree := D.agree

end
end ACSP.Inversion.ProjectivePair.Cech
