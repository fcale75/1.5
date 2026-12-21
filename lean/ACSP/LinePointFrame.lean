import ACSP.LineRationalValue

/-! # A choice of frame at a rational point evaluates all local sections -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k : Type} [Field k] {X : Scheme.{0}} {U V W : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} (x : Spec (CommRingCat.of k) ⟶ X)
set_option maxHeartbeats 1200000

open LocalFrameMap RationalValue
variable {L : X.Modules}

structure PointFrame (L : X.Modules) (z : X) where
  dom : X.Opens
  mem : z ∈ dom
  t : Γ(L,dom)
  frame : LocalFrameMap.FrameOn L dom t

namespace PointFrame
variable {x} (B : PointFrame L (origin x))

def coefficient (s : Γ(L,U)) : Γ(X,U ⊓ B.dom) :=
  ((B.frame _ (inf_le_right : U ⊓ B.dom ≤ B.dom)).2
    (LocalFrameMap.res L inf_le_left s)).choose

theorem expand (s : Γ(L,U)) :
    B.coefficient s • LocalFrameMap.res L (inf_le_right : U ⊓ B.dom ≤ B.dom) B.t =
      LocalFrameMap.res L inf_le_left s :=
  ((B.frame _ inf_le_right).2 _).choose_spec

def read (hx : origin x ∈ U) (s : Γ(L,U)) : k :=
  value x (U := U ⊓ B.dom) ⟨hx,B.mem⟩ (B.coefficient s)

theorem read_eq (hx : origin x ∈ U) (s : Γ(L,U)) (a : Γ(X,U ⊓ B.dom))
    (h : a • LocalFrameMap.res L (inf_le_right : U ⊓ B.dom ≤ B.dom) B.t =
      LocalFrameMap.res L inf_le_left s) :
    B.read hx s = value x (U := U ⊓ B.dom) ⟨hx,B.mem⟩ a := by
  have eq := (B.frame _ (inf_le_right : U ⊓ B.dom ≤ B.dom)).1 ((B.expand s).trans h.symm)
  exact congrArg (value x (U := U ⊓ B.dom) ⟨hx,B.mem⟩) eq

theorem read_res (h : V ≤ U) (hx : origin x ∈ V) (s : Γ(L,U)) :
    B.read hx (LocalFrameMap.res L h s) = B.read (h hx) s := by
  let b : V ⊓ B.dom ≤ U ⊓ B.dom := inf_le_inf_right B.dom h
  refine (B.read_eq hx _ (X.presheaf.map (homOfLE b).op (B.coefficient s)) ?_).trans
    (restrict_value x b _ _)
  have e := congrArg (LocalFrameMap.res L b) (B.expand s)
  unfold LocalFrameMap.res at e ⊢
  rw [L.map_smul,SectionProduct.restrict_twice,SectionProduct.restrict_twice] at e
  rw [SectionProduct.restrict_twice]
  exact e

theorem read_nonzero (hx : origin x ∈ U) (s : Γ(L,U)) :
    B.read hx s ≠ 0 ↔ GeneratesNear L (origin x) s := by
  let j : U ⊓ B.dom ≤ B.dom := inf_le_right
  have fr : LocalFrameMap.FrameOn L (U ⊓ B.dom) (LocalFrameMap.res L j B.t) := by
    intro W w
    unfold LocalFrameMap.res
    rw [SectionProduct.restrict_twice]
    exact B.frame W _
  have e := generates_restrict (inf_le_left : U ⊓ B.dom ≤ U) (origin x) ⟨hx,B.mem⟩ s
  change GeneratesNear L (origin x) (LocalFrameMap.res L _ s) ↔ _ at e
  rw [← e,← B.expand,generates_basic fr]
  exact (not_congr (RationalValue.basic x (U := U ⊓ B.dom) ⟨hx,B.mem⟩ (B.coefficient s))).symm.trans not_not

end PointFrame
end
end ACSP.Inversion.ProjectivePair.Cech
