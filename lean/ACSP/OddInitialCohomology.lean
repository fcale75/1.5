import ACSP.OddCohomologyTheta

/-! # The image of the initial cohomology at every odd level -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj
open LocalFrameMap
noncomputable section

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]

set_option maxHeartbeats 800000

namespace OddCohomology
open scoped Classical

variable [CharP k 2] {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    (L : X.left.Modules) (van : ∀ j : OddIndex, affineAcyclic (bundle L j))


open Scheme.Modules

def fromBase (j : OddIndex) : firstCohomology X.hom D L →ₗ[k] H D L j :=
  pullFirstOver (Over.w ((𝟙 X)^j.n)) D D (van j) (LocalFrameMap.pull (times X j) L)

theorem fromBase_step {i j : OddIndex} (h : i ≤ j) (x : firstCohomology X.hom D L) :
    step D L van i j h (fromBase D L van i x) = fromBase D L van j x := by
  refine (pullFirstOver_comp D D D (Over.w ((𝟙 X)^i.n)) (Over.w ((𝟙 X)^(ratio h).n))
    (Over.w ((𝟙 X)^j.n)) (step_eq h) (van i) (van j) _ _ x).trans ?_
  exact congrArg (fun a => pullFirstOver (Over.w ((𝟙 X)^j.n)) D D (van j) a x)
    (transition_unit L (step_eq h))

theorem fromBase_inc (j : OddIndex) (x : firstCohomology X.hom D L) :
    inc D L van j (fromBase D L van j x) = inc D L van 1 (fromBase D L van 1 x) := by
  have h : (1 : OddIndex) ≤ j := ⟨j,(_root_.mul_one j).symm⟩
  rw [← fromBase_step D L van h,inc_step]

omit [GrpObj X] [CharP k 2] in
theorem identity_unit : IsIso (LocalFrameMap.pull (𝟙 X.left) L) := by
  have eq := unit_conjugateEquiv Adjunction.id (pullbackPushforwardAdjunction (𝟙 X.left))
    (pullbackId X.left).hom L
  rw [conjugateEquiv_pullbackId_hom] at eq
  let v := (pushforward (𝟙 X.left)).map ((pullbackId X.left).hom.app L)
  have h : (pushforwardId X.left).inv.app L = LocalFrameMap.pull (𝟙 X.left) L ≫ v := by
    change 𝟙 L ≫ _ = _ at eq
    rw [Category.id_comp] at eq
    exact eq
  have : IsIso (LocalFrameMap.pull (𝟙 X.left) L ≫ v) := by rw [← h]; infer_instance
  exact IsIso.of_isIso_comp_right _ v

theorem fromBase_bijective : Function.Bijective (fromBase D L van 1) := by
  have aux (f : X.left ⟶ X.left) (e : f = 𝟙 _) (hf : f ≫ X.hom = X.hom)
      (v : affineAcyclic ((pullback f).obj L)) :
      Function.Bijective (pullFirstOver hf D D v (LocalFrameMap.pull f L)) := by
    subst f
    let a := LocalFrameMap.pull (𝟙 X.left) L ≫
      (pushforwardId X.left).hom.app ((pullback (𝟙 X.left)).obj L)
    have := identity_unit L
    have ha : IsIso a := by unfold a; infer_instance
    have h : pullFirstOver hf D D v (LocalFrameMap.pull (𝟙 X.left) L) = firstMap X.hom D a :=
      LinearMap.ext (pullFirstOver_identity D v _)
    rw [h]
    refine ⟨firstMap_injective_iso D _,fun y => ⟨firstMap X.hom D (inv a) y,?_⟩⟩
    rw [firstMap_comp,IsIso.inv_hom_id,firstMap_identity]
  exact aux (times X 1) (by rw [times,OddIndex.n_one,pow_one]; rfl)
    (Over.w ((𝟙 X)^(1 : OddIndex).n)) (van 1)

variable [IsCommMonObj X] [IsProper X.hom] [ConnectedSpace X.left] [IsAlgClosed k]
    (et : oddEtale X) (free : locallyFreeOne L)

def initial (et : oddEtale X) (free : locallyFreeOne L) :
    firstCohomology X.hom D L ≃ₗ[k] space D L van 1 :=
  (LinearEquiv.ofBijective _ (fromBase_bijective D L van)).trans
    (identify D L van et free 1)

theorem initial_at (j : OddIndex) (x : firstCohomology X.hom D L) :
    (identify D L van et free j (fromBase D L van j x)).val =
      (initial D L van et free x).val := fromBase_inc D L van j x
end OddCohomology

end
end ACSP.Inversion.ProjectivePair.Cech

