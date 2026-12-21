import ACSP.PullGenerator
import ACSP.LineBundleSections
import ACSP.SquareProduct

/-! # A local multiple of a frame generates precisely on its basic open -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X Y : Scheme.{0}} {L : Y.Modules} {M : X.Modules} {U V : Y.Opens}

theorem generates_restrict (v : V ≤ U) (x : Y) (hx : x ∈ V) (u : Γ(L,U)) :
    GeneratesNear L x (L.presheaf.map (homOfLE v).op u) ↔ GeneratesNear L x u := by
  constructor
  · rintro ⟨W,h,hw,b⟩
    refine ⟨W,h.trans v,hw,fun Z l => ?_⟩
    have r := b Z l
    rw [SectionProduct.restrict_twice] at r
    exact r
  · rintro ⟨W,h,hw,b⟩
    refine ⟨V ⊓ W,inf_le_left,⟨hx,hw⟩,fun Z l => ?_⟩
    rw [SectionProduct.restrict_twice]
    exact b Z (l.trans inf_le_right)

theorem generates_basic {u : Γ(L,U)} (frame : LocalFrameMap.FrameOn L U u)
    (a : Γ(Y,U)) (x : Y) :
    GeneratesNear L x (a • u) ↔ x ∈ Y.basicOpen a := by
  constructor
  · rintro ⟨V,h,hx,b⟩
    let r := homOfLE h
    let y := L.presheaf.map r.op u
    let c := Y.presheaf.map r.op a
    have gen : TensorFrame.Generator Γ(Y,V) (c • y) := by
      have g := b V le_rfl
      rw [L.map_smul] at g
      exact g
    obtain ⟨d,hd⟩ := gen.2 y
    have e : d * c = 1 := by
      apply (frame V h).1
      change (d*c) • y = (1 : Γ(Y,V)) • y
      rw [mul_smul,one_smul]
      exact hd
    have hc : IsUnit c := ⟨⟨c,d,(mul_comm _ _).trans e,e⟩,rfl⟩
    have eq := Y.basicOpen_of_isUnit hc
    unfold c at eq
    rw [Scheme.basicOpen_res] at eq
    exact (show x ∈ V ⊓ Y.basicOpen a by rwa [eq]).2
  intro hx
  refine ⟨Y.basicOpen a,Y.basicOpen_le a,hx,fun W h => ?_⟩
  rw [L.map_smul]
  exact TensorFrame.scale_unit (frame W _) (unit_on_smaller a h)

end
end ACSP.Inversion.ProjectivePair.Cech
