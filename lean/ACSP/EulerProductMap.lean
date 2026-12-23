import ACSP.EulerDeckCoordinate
import ACSP.EulerPulledProduct
namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y : Scheme.{0}} {M N L : X.Modules} {U : X.Opens}

variable {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) {f : Y ⟶ X}
variable {G : Type} [Group G] [Fintype G]

def productMap (T : TensorPairing ((Scheme.Modules.pullback f).obj M)
    ((Scheme.Modules.pullback f).obj N) ((Scheme.Modules.pullback f).obj L))
    (z : Γ((Scheme.Modules.pullback f).obj M,⊤)) :
    Sections p (directImage N f) ⊤ →ₗ[k] Sections p (directImage L f) ⊤ where
  toFun x := T.mul ⊤ z x
  map_add' := map_add (T.mul ⊤ z)
  map_smul' a x := map_smul (T.mul ⊤ z) (show Γ(Y,⊤) from f.app ⊤ (scalars p ⊤ a))
    (show Γ((Scheme.Modules.pullback f).obj N,⊤) from x)

theorem product_coord {e : Γ(M,U)} {u : Γ(N,U)} {w : Γ(L,U)}
    (T : TensorPairing M N L) (eq : T.mul U e u = w)
    (hu : TensorFrame.Generator Γ(X,U) u) (hw : TensorFrame.Generator Γ(X,U) w)
    {b : Γ(X,U)} {z : Γ(M,⊤)} (hz : LocalFrameMap.res M le_top z = b • e)
    (t : Γ(N,⊤)) : coord hw (T.mul ⊤ z t) = b * coord hu t := by
  apply hw.1
  change coord hw _ • w = _ • w
  rw [coord_eq,← T.natural,hz,← coord_eq hu t,map_smul (T.mul U),
    LinearMap.smul_apply,map_smul,eq,mul_smul]

theorem trace_descends (I : InvariantSections p N L G) (x : Sections p L ⊤) :
    ∃ y, onSections p I.pull ⊤ y = ∑ g, onSections p (I.act g) ⊤ x := by
  apply I.descend
  intro g
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => ?_)
  rw [show (Equiv.mulLeft g) h = g*h from rfl,← I.comp]
  rfl

end
end ACSP.Polarization.Euler
